import Sumner_CatalogMixed
import Sumner_EqualScore
import Sumner_LastMixedCounts
import Sumner_LeafTrials
import Sumner_MoreOrderThirteen
import Sumner_NearPieces
import Sumner_PilotChildren02
import Sumner_PilotChildren03
import Sumner_PilotChildren05
import Sumner_PilotChildren06
import Sumner_PilotChildren08
import Sumner_PilotChildren10
import Sumner_PilotChildren12
import Sumner_PilotChildren19
import Sumner_PilotChildren20
import Sumner_PilotChildren22
import Sumner_PilotChildren23
import Sumner_PilotChildren24
import Sumner_PilotChildren27
import Sumner_PilotChildren28
import Sumner_PortCases01
import Sumner_PortCases02
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases08
import Sumner_PortCases09
import Sumner_PortCases11
import Sumner_PortCases12
import Sumner_PortCases14
import Sumner_PortCases15
import Sumner_PortCases16
import Sumner_PortCases17
import Sumner_PortPilotPieces
import Sumner_PureSites01
import Sumner_PureSites02
import Sumner_PureSites03
import Sumner_PureSites04
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer04x03
import Sumner_PureSitesLayer04x04
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer05x03
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x02
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer08x02
import Sumner_PureSitesLayer08x03
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer09x02
import Sumner_PureSitesLayer10x02
import Sumner_PureSitesLayer12x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer06x01Part04
import Sumner_ShortGapsLayer08x01Part03
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_Thirteen
import Sumner_TwoPivotBases

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem ceba11da9a65d539d : Universal (edge c8acd22520f9aa23f) 8 :=
  LeafCertificates.relabel c8acd22520f9aa23f PilotChildren.g194 ([4, 0, 5, 6, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg194) (by decide)

theorem c99dc381d249891b3 : Universal (edge cb3b354b04579d42e) 9 :=
  LeafCertificates.relabel cb3b354b04579d42e PortBatch.g759 ([1, 3, 4, 2, 5, 6, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg759) (by decide)

theorem caff977fb18a39ff8 : Universal (edge c06182d31e4a7708e) 7 :=
  LeafCertificates.relabel c06182d31e4a7708e PortBatch.g502 ([1, 2, 0, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg502) (by decide)

theorem c2bda9f4baf704263 : Universal (edge c0c794f79d826723f) 10 :=
  LeafCertificates.relabel c0c794f79d826723f PortBatch.g807 ([1, 0, 5, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg807) (by decide)

theorem cf0e7794b3c78f130 : Universal (edge c8e0da896c6547542) 13 :=
  LeafCertificates.relabel c8e0da896c6547542 PortBatch.g804 ([1, 0, 6, 7, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg804) (by decide)

theorem c4979563de18cf30e : Universal (edge ccd89de65e24d098e) 9 :=
  LeafCertificates.relabel ccd89de65e24d098e PilotChildren.g724 ([0, 5, 1, 4, 6, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg724) (by decide)

theorem c271d0f535e275189 : Universal (edge cd7ed48f4e3a3c5e3) 12 :=
  LeafCertificates.relabel cd7ed48f4e3a3c5e3 PendantCases.g777 ([9, 0, 1, 6, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg777) (by decide)

theorem cb2ff6eb1c45fce0f : Universal (edge c72ab5b6b88a98a53) 8 :=
  LeafCertificates.relabel c72ab5b6b88a98a53 PilotChildren.g194 ([0, 5, 6, 1, 4, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg194) (by decide)

theorem ce54d2f1dc04824ba : Universal (edge cee768a5437632b97) 10 :=
  LeafCertificates.relabel cee768a5437632b97 PendantCases.g791 ([8, 0, 1, 5, 2, 3, 4, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg791) (by decide)

theorem c76a96d370f46f300 : Universal (edge c483ef725bee35b2c) 14 :=
  LeafCertificates.relabel c483ef725bee35b2c PendantCorners59.g47 ([0, 1, 2, 3, 4, 7, 8, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners59.boundg47) (by decide)

theorem ccb29d983fef2c20c : Universal (edge c647b159ae297376e) 7 :=
  LeafCertificates.relabel c647b159ae297376e PilotChildren.g222 ([0, 4, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg222) (by decide)

theorem cef872b097388ee0d : Universal (edge cdd77832f19c984a6) 11 :=
  LeafCertificates.relabel cdd77832f19c984a6 PendantCorners59.g41 ([0, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PendantCorners59.boundg41) (by decide)

def s50cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s50coreCost t) (3-(r+2*t))

theorem c641f2abd9de572d0 : Universal (edge c38a81b2aaa43159a) 7 :=
  LeafCertificates.relabel c38a81b2aaa43159a DeferredCases.g37 ([0, 2, 5, 1, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

theorem c2cde82fa31b20292 : Universal (edge ce4a68a9733310c51) 13 :=
  LeafCertificates.relabel ce4a68a9733310c51 PendantCases.g760 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg760) (by decide)

theorem c23a8348e60879da8 : Universal (edge cc4c9b5f48700e023) 8 :=
  LeafCertificates.relabel cc4c9b5f48700e023 PortBatch.g304 ([5, 1, 2, 6, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem ccc45e9db06c39b10 : Universal (edge c248ddada01263ce9) 10 :=
  LeafCertificates.relabel c248ddada01263ce9 PureSites.g1860 ([1, 3, 4, 2, 5, 6, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1860) (by decide)

theorem c6e276d1a631c66fe : Universal (edge c0c8830b01f4936c6) 7 :=
  LeafCertificates.relabel c0c8830b01f4936c6 DeferredCases.g38 ([0, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem c00534cfb71356c44 : Universal (edge c38dff00a0ae589bb) 9 :=
  LeafCertificates.relabel c38dff00a0ae589bb PureSites.g1060 ([3, 2, 1, 5, 6, 4, 0, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1060) (by decide)

theorem c08b64eecd094a918 : Universal (edge c8735045c801d4dbc) 7 :=
  LeafCertificates.relabel c8735045c801d4dbc PortBatch.g442 ([5, 0, 1, 2, 6, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg442) (by decide)

theorem c67dfb5d5f1543f53 : Universal (edge c209f0734e3c996d2) 11 :=
  LeafCertificates.relabel c209f0734e3c996d2 PortBatch.g444 ([3, 2, 0, 6, 7, 1, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg444) (by decide)

theorem c118a95bb33053425 : Universal (edge c57f3352dc3794573) 12 :=
  LeafCertificates.relabel c57f3352dc3794573 PortBatch.g441 ([3, 2, 0, 7, 8, 1, 6, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg441) (by decide)

theorem cad8ffad722f210f2 : Universal (edge ccc3b6ef891e1ed5b) 11 :=
  LeafCertificates.relabel ccc3b6ef891e1ed5b ShortGaps.g441 ([7, 2, 1, 3, 4, 5, 8, 0, 6]).get false (by decide) (by decide) (by exact @ShortGaps.boundg441) (by decide)

theorem cc04ebe5e261e711d : Universal (edge cbcc6eda6ff1facfb) 7 :=
  LeafCertificates.relabel cbcc6eda6ff1facfb DeferredCases.g37 ([0, 2, 5, 1, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

theorem c4c609de53844f53f : Universal (edge c40e250419898a2cf) 3 :=
  LeafCertificates.relabel c40e250419898a2cf NearLeaf.g28 ([1, 0, 2]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

theorem cf75da169794cb338 : Universal (edge cf4cb2d4b71c34f03) 8 :=
  LeafCertificates.relabel cf4cb2d4b71c34f03 PortBatch.g304 ([1, 2, 6, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem cc46f3fb7b0b5e27a : Universal (edge c0afd10af4261cee5) 11 :=
  LeafCertificates.relabel c0afd10af4261cee5 LeafTrials.g25 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem cfa07d62bcbcac1d3 : Universal (edge c2b76e6bc52179ec0) 13 :=
  LeafCertificates.relabel c2b76e6bc52179ec0 PendantCases.g381 ([1, 0, 5, 6, 7, 8, 9, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg381) (by decide)

theorem cb852e87db0946666 : Universal (edge c9c42a801501d6e64) 12 :=
  LeafCertificates.relabel c9c42a801501d6e64 PendantCases.g140 ([0, 1, 4, 5, 6, 7, 8, 2, 3]).get true (by decide) (by decide) (by exact @PendantCases.boundg140) (by decide)

def s51cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s51coreCost t) (3-(r+2*t))

theorem ce640daee8e642e8d : Universal (edge c41b27247f46319a6) 9 :=
  LeafCertificates.relabel c41b27247f46319a6 ShortGaps.g488 ([7, 3, 0, 4, 5, 6, 1, 2]).get true (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem cc859647e381ec0e8 : Universal (edge c806bbdfebdc6313a) 7 :=
  LeafCertificates.relabel c806bbdfebdc6313a PortBatch.g116 ([1, 2, 0, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem c9c05997e9442f251 : Universal (edge cd884565fe624e5d4) 5 :=
  LeafCertificates.relabel cd884565fe624e5d4 PortPilot.g20 ([1, 2, 0, 4, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

def cdd5bb5273c992ed6 : Rooting (rev (edge c878620e7643a5dd2)) :=
  ⟨2,([2, 2, 2, 2, 3, 3, 3, 3, 1, 8, 1, 1, 1]).get,([1, 1, 0, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c099c228cadff2b4f : Rooting (rev (edge cad497245035b6926)) :=
  ⟨2,([2, 2, 2, 2, 3, 3, 3, 3, 1, 8, 1, 1, 1, 0]).get,([1, 1, 0, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem c6822acd566eea1a7 : Universal (edge c97fb34032ef61f7f) 13 :=
  LeafCertificates.relabel c97fb34032ef61f7f PendantCases.g67 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg67) (by decide)

theorem c8e194784b2c544c4 : Universal (edge cab549db1a7b68f25) 8 :=
  LeafCertificates.relabel cab549db1a7b68f25 PortBatch.g119 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem c3e792fce5f08dc78 : Universal (edge cc0210a3653060107) 6 :=
  LeafCertificates.relabel cc0210a3653060107 PortPilot.g15 ([4, 1, 2, 3, 0, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

theorem c35b9125f096c0b56 : Universal (edge c213beb182f8afb67) 5 :=
  LeafCertificates.relabel c213beb182f8afb67 PortPilot.g21 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

theorem c22cda4746035acc1 : Universal (edge c523662e5dee26b74) 9 :=
  LeafCertificates.relabel c523662e5dee26b74 PortBatch.g114 ([1, 2, 0, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem c0eb5124786342df1 : Universal (edge c55b83511c0aee3b5) 7 :=
  LeafCertificates.relabel c55b83511c0aee3b5 PilotChildren.g451 ([3, 0, 6, 4, 5, 2, 1]).get false (by decide) (by decide) (by exact @PilotChildren.boundg451) (by decide)

theorem c4d129593a5fb7556 : Universal (edge cdaaa5515b6fd3c49) 11 :=
  LeafCertificates.relabel cdaaa5515b6fd3c49 NearLeaf.g145 ([1, 0, 2, 3, 8, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem c70071f07b7158a19 : Universal (edge ce5b88a110408b447) 10 :=
  LeafCertificates.relabel ce5b88a110408b447 PureSites.g1875 ([2, 6, 7, 8, 1, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1875) (by decide)

theorem cf78c547291a6a587 : Universal (edge cdb5763844f0adf54) 13 :=
  LeafCertificates.relabel cdb5763844f0adf54 PortBatch.g890 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

theorem c957e1869d573fa25 : Universal (edge c80fb925ce0c40873) 11 :=
  LeafCertificates.relabel c80fb925ce0c40873 PendantCorners09.g48 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg48) (by decide)

theorem c078c9b6ec9e496e7 : Universal (edge cd939cccdd634f5d8) 13 :=
  LeafCertificates.relabel cd939cccdd634f5d8 PendantCases.g95 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCases.boundg95) (by decide)

theorem c1a27781e1ad171b1 : Universal (edge c61f31a5f5485ed9c) 10 :=
  LeafCertificates.relabel c61f31a5f5485ed9c PilotChildren.g120 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PilotChildren.boundg120) (by decide)

theorem cef808e88b995ef0e : Universal (edge c2397c2725017024f) 9 :=
  LeafCertificates.relabel c2397c2725017024f PortPilot.g78 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg78) (by decide)

theorem c1c9ff28679bb936c : Universal (edge c304279efffee451a) 7 :=
  LeafCertificates.relabel c304279efffee451a PortPilot.g28 ([1, 2, 3, 0, 5, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg28) (by decide)

theorem c81aecfe3c6b78b14 : Universal (edge c8441b223f2a7b498) 12 :=
  LeafCertificates.relabel c8441b223f2a7b498 PendantCases.g679 ([0, 7, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg679) (by decide)

theorem c9d7a4cc2e55ce86e : Universal (edge c3a958a1d8c0404df) 7 :=
  LeafCertificates.relabel c3a958a1d8c0404df PortPilot.g9 ([5, 1, 2, 3, 4, 0, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem c23eddd0bb74fe24c : Universal (edge c7448d3f458a11a49) 13 :=
  LeafCertificates.relabel c7448d3f458a11a49 PureSites.g978 ([1, 7, 8, 9, 10, 0, 5, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg978) (by decide)

theorem c29c33d73b0b18a50 : Universal (edge c60e7fa1cbd4814df) 17 :=
  LeafCertificates.relabel c60e7fa1cbd4814df PendantCases.g130 ([0, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg130) (by decide)

theorem c03a809ba92206cef : Universal (edge c5d4412ab1d1a0783) 11 :=
  LeafCertificates.relabel c5d4412ab1d1a0783 NearLeaf.g137 ([5, 4, 6, 7, 1, 0, 2, 3, 8]).get true (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

theorem c20f072aefff6bc09 : Universal (edge cbad09840637137ff) 9 :=
  LeafCertificates.relabel cbad09840637137ff PilotChildren.g1037 ([6, 0, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg1037) (by decide)

theorem c720b354d61daf5f9 : Universal (edge cd1a0f86ed5f0560b) 13 :=
  LeafCertificates.relabel cd1a0f86ed5f0560b PortBatch.g458 ([1, 0, 7, 8, 2, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg458) (by decide)

theorem c8e3f9dbe53076800 : Universal (edge c2e34c05e1c7db920) 7 :=
  LeafCertificates.relabel c2e34c05e1c7db920 PortPilot.g9 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem c558fe602a45220b3 : Universal (edge c3fe8da7e15fdf1f0) 11 :=
  LeafCertificates.relabel c3fe8da7e15fdf1f0 PureSites.g632 ([1, 0, 7, 2, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg632) (by decide)

theorem c32d49731d8716b85 : Universal (edge c66fcddc15a3e0981) 11 :=
  LeafCertificates.relabel c66fcddc15a3e0981 PureSites.g650 ([3, 0, 9, 4, 6, 7, 8, 1, 2, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg650) (by decide)

theorem ccf58e8743b00d386 : Universal (edge cd868ddc4a366857a) 9 :=
  LeafCertificates.relabel cd868ddc4a366857a PortBatch.g351 ([1, 2, 3, 0, 5, 6, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg351) (by decide)

theorem c7d0f188aa93e0881 : Universal (edge c1e1084dba1d545f0) 7 :=
  LeafCertificates.relabel c1e1084dba1d545f0 PureSites.g792 ([0, 1, 3, 4, 5, 6, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg792) (by decide)

theorem cdbbbea2889153a86 : Universal (edge cad9c1d8474a3f6ce) 6 :=
  LeafCertificates.relabel cad9c1d8474a3f6ce PortPilot.g15 ([2, 1, 4, 5, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

theorem c143bdb7e0e4a0d64 : Universal (edge c66cbb88b48d6b869) 9 :=
  LeafCertificates.relabel c66cbb88b48d6b869 PortBatch.g232 ([2, 3, 1, 7, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

theorem cc55475566ea47a27 : Universal (edge c6603ce203cbb9544) 7 :=
  LeafCertificates.relabel c6603ce203cbb9544 PortBatch.g352 ([1, 2, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

theorem c671101d02b5d5548 : Universal (edge c659d18634b9d0ee3) 5 :=
  LeafCertificates.relabel c659d18634b9d0ee3 PortBatch.g314 ([1, 2, 0, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem c86d50ce55a59c604 : Universal (edge c162442da14287f29) 7 :=
  LeafCertificates.relabel c162442da14287f29 PilotChildren.g286 ([1, 2, 0, 3, 5, 4, 6]).get true (by decide) (by decide) (by exact @PilotChildren.boundg286) (by decide)

theorem cca4d4618c37bddc1 : Universal (edge cd3b9aaac873c5816) 8 :=
  LeafCertificates.relabel cd3b9aaac873c5816 PortBatch.g304 ([1, 6, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem c63191a234ad7eef8 : Universal (edge c268202362847b14e) 12 :=
  LeafCertificates.relabel c268202362847b14e PendantCases.g131 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg131) (by decide)

def s52cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s52coreCost t) (3-(r+2*t))

theorem cfd84f1cb8266e4de : Universal (edge c0c9d09af820696ce) 12 :=
  LeafCertificates.relabel c0c9d09af820696ce PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

def c8c4caf4a32fb9d7a : Rooting (rev (edge c2ef93980238bbda2)) :=
  ⟨3,([1, 2, 3, 3, 3, 3, 3, 1, 7, 8, 8, 8, 1]).get,([3, 2, 1, 0, 1, 1, 1, 3, 4, 5, 5, 5, 3]).get,rfl,by decide,by decide,by decide⟩

def cae0403a7484ff7d1 : Rooting (rev (edge c46777cd2db064270)) :=
  ⟨3,([1, 2, 3, 3, 3, 3, 3, 1, 7, 8, 8, 8, 1, 0]).get,([3, 2, 1, 0, 1, 1, 1, 3, 4, 5, 5, 5, 3, 4]).get,rfl,by decide,by decide,by decide⟩

theorem c8c60306f864c871f : Universal (edge c89571b5e53d10df5) 14 :=
  LeafCertificates.relabel c89571b5e53d10df5 PendantCorners08.g28 ([0, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg28) (by decide)

theorem c0ddc5c0da0287c1c : Universal (edge cc0d9b3a5b28e95c6) 10 :=
  LeafCertificates.relabel cc0d9b3a5b28e95c6 PureSites.g2707 ([2, 0, 1, 6, 5, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2707) (by decide)

theorem c87e05857e56daa65 : Universal (edge c888e7f4d822f31ed) 16 :=
  LeafCertificates.relabel c888e7f4d822f31ed PendantCorners08.g109 ([0, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 2, 13]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg109) (by decide)

theorem c703a72c761791d45 : Universal (edge c0ed6ac4bee3ca576) 11 :=
  LeafCertificates.relabel c0ed6ac4bee3ca576 MoreThirteen.g2 ([0, 2, 1, 6, 7, 8, 9, 3, 4, 5]).get false (by decide) (by decide) (by exact @MoreThirteen.boundg2) (by decide)

theorem c04e04f4b24871074 : Universal (edge c84f928baf91926c5) 12 :=
  LeafCertificates.relabel c84f928baf91926c5 PureSites.g2705 ([2, 0, 1, 7, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg2705) (by decide)

theorem c5dd9063322d1e8f8 : Universal (edge c5eafef575eb37fe3) 8 :=
  LeafCertificates.relabel c5eafef575eb37fe3 DeferredCases.g45 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem c7248983c638f1e0b : Universal (edge c628d12a9047e0489) 13 :=
  LeafCertificates.relabel c628d12a9047e0489 DeferredCases.g44 ([7, 6, 1, 0, 2, 3, 4, 5, 8, 9, 10]).get false (by decide) (by decide) (by exact @DeferredCases.boundg44) (by decide)

theorem c15c1cc04a09d97e9 : Universal (edge c69428e767b90def1) 14 :=
  LeafCertificates.relabel c69428e767b90def1 PureSites.g2702 ([2, 0, 1, 8, 7, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg2702) (by decide)

theorem c2505fb58881d5649 : Universal (edge ccf3577da18075be2) 19 :=
  LeafCertificates.relabel ccf3577da18075be2 PendantCases.g100 ([0, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 2, 13, 14, 15]).get false (by decide) (by decide) (by exact @PendantCases.boundg100) (by decide)

theorem ce67ab83a77798b68 : Universal (edge cc3fc15cd954d7016) 9 :=
  LeafCertificates.relabel cc3fc15cd954d7016 TwoPivotBases.g34 ([0, 7, 8, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @TwoPivotBases.boundg34) (by decide)

theorem ce4b1243f942ade9a : Universal (edge cc0f5ba8c3a4e488d) 10 :=
  LeafCertificates.relabel cc0f5ba8c3a4e488d PendantCorners21.g21 ([3, 1, 2, 0, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners21.boundg21) (by decide)

theorem c2de9b535149c44a0 : Universal (edge c0089747bc4d409e8) 20 :=
  LeafCertificates.relabel c0089747bc4d409e8 PendantCases.g108 ([0, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 2, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @PendantCases.boundg108) (by decide)

theorem c117a12f5bc178a8d : Universal (edge c822d18f267911454) 10 :=
  LeafCertificates.relabel c822d18f267911454 TwoPivotBases.g27 ([0, 8, 9, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @TwoPivotBases.boundg27) (by decide)

theorem caa0eeda801ecf82b : Universal (edge cb4b753e31c30f8db) 12 :=
  LeafCertificates.relabel cb4b753e31c30f8db PendantCases.g693 ([0, 7, 8, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg693) (by decide)

theorem c1f4992f2ed2d68e0 : Universal (edge c24f493573ea813b4) 21 :=
  LeafCertificates.relabel c24f493573ea813b4 PendantCases.g113 ([0, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 2, 13, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @PendantCases.boundg113) (by decide)

theorem cf05476d98e49a6ad : Universal (edge cdf7c7778bbeb0e2f) 22 :=
  LeafCertificates.relabel cdf7c7778bbeb0e2f PendantCases.g118 ([0, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 1, 2, 13, 14, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @PendantCases.boundg118) (by decide)

theorem cf1f69d5fa6c724c2 : Universal (edge cd69ecd9dc9e2eb34) 11 :=
  LeafCertificates.relabel cd69ecd9dc9e2eb34 NearLeaf.g145 ([0, 1, 2, 3, 8, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem cda59b0e758e2a759 : Universal (edge cad6cd289e8536748) 6 :=
  LeafCertificates.relabel cad6cd289e8536748 PureSites.g1059 ([3, 4, 0, 1, 2, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1059) (by decide)

theorem cad0870233059341c : Universal (edge c3da958aaa5f0fa52) 11 :=
  LeafCertificates.relabel c3da958aaa5f0fa52 AllSeventy.g141 ([0, 7, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @AllSeventy.boundg141) (by decide)

theorem ce788717c6c30f859 : Universal (edge cd00ea474f73d8fc9) 10 :=
  LeafCertificates.relabel cd00ea474f73d8fc9 PortBatch.g298 ([0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem c3acd9d7dd82031f1 : Universal (edge c27c2c172ca256ddb) 8 :=
  LeafCertificates.relabel c27c2c172ca256ddb PortBatch.g802 ([5, 6, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem c5d5ae720ef315f00 : Universal (edge cc13e5929990fdf87) 19 :=
  LeafCertificates.relabel cc13e5929990fdf87 PendantCases.g248 ([5, 4, 6, 7, 8, 10, 9, 11, 12, 13, 0, 1, 2, 3, 14, 15]).get false (by decide) (by decide) (by exact @PendantCases.boundg248) (by decide)

theorem cf7150ffc3ef66dd9 : Universal (edge cd99326aba692e53b) 12 :=
  LeafCertificates.relabel cd99326aba692e53b PendantCorners07.g5 ([0, 1, 2, 3, 4, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg5) (by decide)

theorem c2266dbbf7a676734 : Universal (edge c76ad6d134ebb1c3d) 8 :=
  LeafCertificates.relabel c76ad6d134ebb1c3d DeferredCases.g45 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem c31f64b072166a379 : Universal (edge cc9ada49401b23505) 20 :=
  LeafCertificates.relabel cc9ada49401b23505 PendantCases.g254 ([5, 4, 6, 7, 8, 10, 9, 11, 12, 13, 0, 1, 2, 3, 14, 15, 16]).get false (by decide) (by decide) (by exact @PendantCases.boundg254) (by decide)

theorem c646aba2f924ef0ef : Universal (edge ce9af69de960b759d) 14 :=
  LeafCertificates.relabel ce9af69de960b759d PendantCorners59.g3 ([0, 1, 2, 3, 4, 8, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg3) (by decide)

theorem c2542c5206b5ce57d : Universal (edge c2839ff007922bd4d) 12 :=
  LeafCertificates.relabel c2839ff007922bd4d TwoPivotBases.g30 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @TwoPivotBases.boundg30) (by decide)

theorem cf21aaffb4f0185ec : Universal (edge c972f79069150f076) 21 :=
  LeafCertificates.relabel c972f79069150f076 PendantCases.g257 ([5, 4, 6, 7, 8, 10, 9, 11, 12, 13, 0, 1, 2, 3, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @PendantCases.boundg257) (by decide)

theorem cbff5e6d05edb766b : Universal (edge c8ab4d15edd814e0b) 7 :=
  LeafCertificates.relabel c8ab4d15edd814e0b DeferredCases.g41 ([5, 6, 0, 2, 3, 4, 1]).get true (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

theorem ce70bf4a9cbcb9fb3 : Universal (edge cd093824c7f2b71d4) 11 :=
  LeafCertificates.relabel cd093824c7f2b71d4 PendantCorners61.g12 ([0, 1, 2, 3, 4, 7, 6, 5]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg12) (by decide)

theorem c3c186fd7a8f174a6 : Universal (edge c6814805fe360f676) 9 :=
  LeafCertificates.relabel c6814805fe360f676 ShortGaps.g437 ([0, 6, 2, 1, 3, 4, 7, 5]).get false (by decide) (by decide) (by exact @ShortGaps.boundg437) (by decide)

theorem c2fafef53a9c78988 : Universal (edge cbe4d9ce4104b0097) 14 :=
  LeafCertificates.relabel cbe4d9ce4104b0097 PendantCorners61.g3 ([0, 1, 2, 3, 4, 8, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg3) (by decide)

theorem c276db01dbc14f0ac : Universal (edge cb4335ad22533501d) 11 :=
  LeafCertificates.relabel cb4335ad22533501d PendantCases.g775 ([7, 0, 1, 2, 3, 6, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg775) (by decide)

theorem ce2081c688a6750c9 : Universal (edge ca68f4879f8cf0192) 11 :=
  LeafCertificates.relabel ca68f4879f8cf0192 PendantCases.g668 ([7, 8, 1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg668) (by decide)

theorem c2cf595783300fb69 : Universal (edge cd4b714aa94cdf409) 9 :=
  LeafCertificates.relabel cd4b714aa94cdf409 PortBatch.g425 ([0, 2, 1, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg425) (by decide)

theorem c43698ff1da9d336a : Universal (edge c448bf76de8d5db53) 11 :=
  LeafCertificates.relabel c448bf76de8d5db53 PureSites.g382 ([1, 0, 2, 5, 6, 7, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg382) (by decide)

theorem c520af80322035608 : Universal (edge c9ad7ed5b4c7396e6) 12 :=
  LeafCertificates.relabel c9ad7ed5b4c7396e6 PendantCorners59.g26 ([0, 1, 2, 3, 4, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg26) (by decide)

theorem c234fc7503f30b271 : Universal (edge c2d9ba1508af1915e) 19 :=
  LeafCertificates.relabel c2d9ba1508af1915e PendantCorners08.g33 ([6, 5, 7, 8, 9, 11, 10, 12, 13, 14, 0, 1, 2, 15, 3, 4]).get true (by decide) (by decide) (by exact @PendantCorners08.boundg33) (by decide)

theorem c6ac3f6b68d4296ae : Universal (edge c4d9f2971d6cc4399) 9 :=
  LeafCertificates.relabel c4d9f2971d6cc4399 PureSites.g1060 ([0, 7, 2, 1, 5, 6, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg1060) (by decide)

theorem ca15585c3e067d6b0 : Universal (edge cad89ecb1aec69bfa) 15 :=
  LeafCertificates.relabel cad89ecb1aec69bfa PendantCorners62.g3 ([0, 1, 2, 3, 4, 8, 6, 7, 5]).get false (by decide) (by decide) (by exact @PendantCorners62.boundg3) (by decide)

theorem c72ca86e1e558363f : Universal (edge c3ff0bccecb92e51c) 11 :=
  LeafCertificates.relabel c3ff0bccecb92e51c ShortGaps.g441 ([0, 6, 2, 1, 3, 4, 7, 8, 5]).get false (by decide) (by decide) (by exact @ShortGaps.boundg441) (by decide)

def s53cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s53coreCost t) (6-(r+2*t))

theorem c40082feee941cce2 : Universal (edge c773baf7adc296f32) 10 :=
  LeafCertificates.relabel c773baf7adc296f32 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem c88731c63056a064e : Universal (edge c427fa205ae60c98c) 22 :=
  LeafCertificates.relabel c427fa205ae60c98c PureSites.g1258 ([0, 4, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1258) (by decide)

def c28db863ec4b99a1a : Rooting (rev (edge c99149b03615287e0)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 7, 1, 10, 11]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3]).get,rfl,by decide,by decide,by decide⟩

def cd7e070ec2ffa6221 : Rooting (rev (edge c14616ac454dd049f)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 7, 1, 10, 11, 0]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 2]).get,rfl,by decide,by decide,by decide⟩

theorem c36b0a0bd9ff19c9c : Universal (edge cdaba38eb5d5c1354) 8 :=
  LeafCertificates.relabel cdaba38eb5d5c1354 PortBatch.g655 ([1, 0, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

def c5549b73c8d224c93 : Rooting (rev (edge c0e106581d1ad2901)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c45fffdc4ec812130 : Rooting (rev (edge c03f0c7f87d6baf0c)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def cc6c00e335aeef590 : Rooting (rev (edge c67bb58aca71f83ed)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem c1b081e799af32f1d : Universal (edge c34c485c6517dd893) 4 :=
  LeafCertificates.relabel c34c485c6517dd893 PortBatch.g8 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem ce2b7d1b75581a8d3 : Universal (edge cdf58c2b3109ea320) 14 :=
  LeafCertificates.relabel cdf58c2b3109ea320 PureSites.g2036 ([3, 4, 5, 6, 7, 0, 1, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg2036) (by decide)

def c2c140a6fd0639050 : Rooting (rev (edge ce734f5fa4dafb8fe)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12, 12, 12, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem cae128bb9806212ef : Universal (edge c14a1c5ab8183947e) 14 :=
  LeafCertificates.relabel c14a1c5ab8183947e PendantCorners08.g58 ([8, 7, 9, 10, 5, 4, 6, 0, 1, 11, 12, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg58) (by decide)

def s54cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 1 else
  if r=2 ∧ t=0 then 1 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s54coreCost t) (7-(r+2*t))

theorem ce9a3d235b945639d : Universal (edge c5b1192246c73d47f) 8 :=
  LeafCertificates.relabel c5b1192246c73d47f PortBatch.g652 ([0, 1, 2, 3, 5, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

def c6230a99d9df20f98 : Rooting (rev (edge ce41c7c6747691491)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 7, 1, 10, 11]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3]).get,rfl,by decide,by decide,by decide⟩

def c5f7626ae9c92394a : Rooting (rev (edge c800c1126daca5f85)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 7, 1, 10, 11, 0]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 2]).get,rfl,by decide,by decide,by decide⟩

def c930fd56d7824f34a : Rooting (rev (edge cc6c7b748e81f161b)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c256bdc60a6265b4c : Rooting (rev (edge c40e4d6ab14d6160e)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem ccd5e728ee1a84c97 : Universal (edge c6464f769be7a6ce3) 4 :=
  LeafCertificates.relabel c6464f769be7a6ce3 PortPilot.g29 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem ca8df79e6bd3644ce : Universal (edge c2b5aba9b6593f4c5) 10 :=
  LeafCertificates.relabel c2b5aba9b6593f4c5 PendantCases.g584 ([4, 1, 5, 0, 2, 3, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg584) (by decide)

theorem c2d0032f94a20f2a0 : Universal (edge cac6cca60c976d8b9) 12 :=
  LeafCertificates.relabel cac6cca60c976d8b9 PendantCases.g602 ([4, 1, 5, 0, 2, 3, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg602) (by decide)

theorem cd689ca1f9ffb3395 : Universal (edge c626c34425d9a1c4e) 7 :=
  LeafCertificates.relabel c626c34425d9a1c4e PureSites.g2131 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg2131) (by decide)

def c98d73a6503ccf094 : Rooting (rev (edge c26225b0940bf1df9)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 10, 0, 12, 12, 12, 12, 12, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def s55cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 1 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s55coreCost t) (7-(r+2*t))

theorem cacd6b21724f7f390 : Universal (edge ce36f3379ca5c856e) 10 :=
  LeafCertificates.relabel ce36f3379ca5c856e PureSites.g1989 ([4, 5, 6, 7, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem c08a99a59fd7b37b5 : Universal (edge c7096fd276e3845a3) 8 :=
  LeafCertificates.relabel c7096fd276e3845a3 PureSites.g146 ([0, 1, 2, 3, 4, 6, 5, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg146) (by decide)

theorem cbc88c0f551c76ead : Universal (edge cee4e89ea49b3bb5f) 8 :=
  LeafCertificates.relabel cee4e89ea49b3bb5f PureSites.g100 ([0, 6, 5, 7, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg100) (by decide)

theorem c8d9217fbedab6f2f : Universal (edge ceafdf31222d4dc6b) 5 :=
  LeafCertificates.relabel ceafdf31222d4dc6b PortBatch.g358 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem c443124cb0b2551c5 : Universal (edge c9ccb01468c3fceac) 8 :=
  LeafCertificates.relabel c9ccb01468c3fceac PilotChildren.g773 ([4, 5, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

theorem c611905f64be89c8d : Universal (edge cb6ba850dd84b4467) 8 :=
  LeafCertificates.relabel cb6ba850dd84b4467 PureSites.g2561 ([1, 0, 6, 7, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg2561) (by decide)

theorem ce65416196645ba45 : Universal (edge c40ef99207b7ed28b) 11 :=
  LeafCertificates.relabel c40ef99207b7ed28b PureSites.g2010 ([3, 4, 5, 6, 7, 0, 1, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg2010) (by decide)

theorem cdd34862c3ade2d81 : Universal (edge c5aee6fbf7ecfe1d4) 12 :=
  LeafCertificates.relabel c5aee6fbf7ecfe1d4 PendantCases.g678 ([0, 9, 7, 8, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg678) (by decide)

theorem c12425b4b56743a89 : Universal (edge c9e40b6e6ebdf5146) 14 :=
  LeafCertificates.relabel c9e40b6e6ebdf5146 PendantCases.g673 ([0, 10, 8, 9, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg673) (by decide)

def s56cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s56coreCost t) (7-(r+2*t))

theorem ca92a0179c2fbb67e : Universal (edge c641e1be9abc0de57) 10 :=
  LeafCertificates.relabel c641e1be9abc0de57 PureSites.g2551 ([1, 0, 6, 7, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg2551) (by decide)

def s57cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s57coreCost t) (7-(r+2*t))

theorem cc53fc52c7c0a82ab : Universal (edge c6e77db722af89dad) 5 :=
  LeafCertificates.relabel c6e77db722af89dad PilotChildren.g356 ([1, 2, 3, 0, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

theorem c4e3e8cfaec9787c5 : Universal (edge c4be518ce6c2676cb) 10 :=
  LeafCertificates.relabel c4be518ce6c2676cb PendantCases.g648 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg648) (by decide)

theorem c7c898b258077d730 : Universal (edge c605953290722a280) 10 :=
  LeafCertificates.relabel c605953290722a280 PendantCorners21.g21 ([1, 2, 3, 0, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCorners21.boundg21) (by decide)

theorem c1666395fc06061d1 : Universal (edge c1ae7c0dc44670721) 16 :=
  LeafCertificates.relabel c1ae7c0dc44670721 PendantCases.g691 ([0, 10, 11, 8, 9, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg691) (by decide)

theorem c13dfb7f88682df08 : Universal (edge c98c41abdd769445d) 14 :=
  LeafCertificates.relabel c98c41abdd769445d PendantCases.g674 ([0, 8, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg674) (by decide)

theorem cf4fcb45eacd2f88b : Universal (edge ca0efb24cf7dab243) 10 :=
  LeafCertificates.relabel ca0efb24cf7dab243 NearLeaf.g11 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem ce02a055805c840fa : Universal (edge c262a541c7ccecc2e) 11 :=
  LeafCertificates.relabel c262a541c7ccecc2e PendantCases.g813 ([0, 8, 9, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg813) (by decide)

theorem c4d915ec883deb1be : Universal (edge cf8a697b464396f3e) 10 :=
  LeafCertificates.relabel cf8a697b464396f3e PendantCases.g792 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg792) (by decide)

theorem cae22c2ba68a9242e : Universal (edge ce89d25a94bf5bcc7) 8 :=
  LeafCertificates.relabel ce89d25a94bf5bcc7 NearLeaf.g35 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg35) (by decide)

theorem c1de796ab92543e06 : Universal (edge c0cfc4a19643e0388) 13 :=
  LeafCertificates.relabel c0cfc4a19643e0388 PendantCases.g809 ([0, 9, 10, 7, 8, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg809) (by decide)

theorem cd0e498507b21be68 : Universal (edge c00657bb1da235ff4) 12 :=
  LeafCertificates.relabel c00657bb1da235ff4 PendantCases.g778 ([0, 7, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg778) (by decide)

theorem c4d07265b8d7e223e : Universal (edge c870eacca8c3f15c1) 5 :=
  LeafCertificates.relabel c870eacca8c3f15c1 PureSites.g12 ([3, 2, 1, 4, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg12) (by decide)

theorem c200e103c4e6af027 : Universal (edge c02a572bfe60ed656) 15 :=
  LeafCertificates.relabel c02a572bfe60ed656 PendantCases.g804 ([0, 10, 11, 8, 9, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg804) (by decide)

theorem cf13d12ecd9e549c6 : Universal (edge c180e530059dd5d31) 14 :=
  LeafCertificates.relabel c180e530059dd5d31 PendantCases.g773 ([0, 8, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg773) (by decide)

theorem cd22575bb4484ba87 : Universal (edge c7acee85fbfead92c) 14 :=
  LeafCertificates.relabel c7acee85fbfead92c PendantCases.g895 ([0, 9, 10, 7, 8, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg895) (by decide)

theorem cb24b38a21818febe : Universal (edge c0414bc8913afa25c) 13 :=
  LeafCertificates.relabel c0414bc8913afa25c PendantCases.g872 ([0, 7, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg872) (by decide)

theorem c5d2b56d8e289e00d : Universal (edge c39d57df3846eacf5) 10 :=
  LeafCertificates.relabel c39d57df3846eacf5 NearLeaf.g149 ([3, 4, 5, 2, 0, 1]).get true (by decide) (by decide) (by exact @NearLeaf.boundg149) (by decide)

theorem cbcbf59c26279884c : Universal (edge c31d17886ba6705b4) 16 :=
  LeafCertificates.relabel c31d17886ba6705b4 PendantCases.g820 ([0, 8, 9, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg820) (by decide)

def s58cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 1 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 1 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s58coreCost t) (7-(r+2*t))

theorem c91e5ed3371108b31 : Universal (edge c3c719c763a3ddec7) 8 :=
  LeafCertificates.relabel c3c719c763a3ddec7 PureSites.g100 ([0, 1, 2, 3, 4, 6, 5, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg100) (by decide)

theorem c486ab4988dcb52bc : Universal (edge c4bd3ec38832c2077) 8 :=
  LeafCertificates.relabel c4bd3ec38832c2077 PilotChildren.g862 ([1, 2, 3, 0, 4, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem c507c734c731db5af : Universal (edge c3ae60d11c0d8aa67) 5 :=
  LeafCertificates.relabel c3ae60d11c0d8aa67 PilotChildren.g356 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

theorem c1c2db4d7e103ca7c : Universal (edge c9f3810b2c21a7dd8) 6 :=
  LeafCertificates.relabel c9f3810b2c21a7dd8 PureSites.g1740 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1740) (by decide)

theorem c635bc5a0830b9f12 : Universal (edge c5bc891bad26871e3) 11 :=
  LeafCertificates.relabel c5bc891bad26871e3 PendantCases.g814 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg814) (by decide)

theorem c69439f4bc417cc86 : Universal (edge c0248da69fc5a9110) 13 :=
  LeafCertificates.relabel c0248da69fc5a9110 PendantCases.g810 ([0, 7, 8, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg810) (by decide)

theorem ca3bcae9c1f5bbea2 : Universal (edge c235ccc78c61e4f57) 15 :=
  LeafCertificates.relabel c235ccc78c61e4f57 PendantCases.g831 ([0, 7, 8, 9, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg831) (by decide)

theorem cc5161452e6f17836 : Universal (edge cf75c1b1d9333c8e7) 15 :=
  LeafCertificates.relabel cf75c1b1d9333c8e7 PendantCases.g805 ([0, 8, 9, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg805) (by decide)

theorem c9609e04cfd3e4dd9 : Universal (edge cd1ce054706b212b5) 15 :=
  LeafCertificates.relabel cd1ce054706b212b5 PendantCases.g850 ([0, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg850) (by decide)

theorem c11fdd9a1fb688b63 : Universal (edge c2e6635948127d0b7) 14 :=
  LeafCertificates.relabel c2e6635948127d0b7 PendantCases.g703 ([0, 7, 8, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg703) (by decide)

theorem c9c4f7be761e70308 : Universal (edge c665753fee9467bca) 8 :=
  LeafCertificates.relabel c665753fee9467bca ShortGaps.g365 ([0, 1, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @ShortGaps.boundg365) (by decide)

theorem ca937c2367d796ec5 : Universal (edge c79eac624d9649660) 7 :=
  LeafCertificates.relabel c79eac624d9649660 PortBatch.g675 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg675) (by decide)

theorem c3056cfff26ddae97 : Universal (edge c22c1946f893f2575) 14 :=
  LeafCertificates.relabel c22c1946f893f2575 ShortGaps.g506 ([0, 1, 2, 3, 4, 8, 9, 5, 6, 7]).get false (by decide) (by decide) (by exact @ShortGaps.boundg506) (by decide)

def s59cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 1 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 1 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s59coreCost t) (7-(r+2*t))

theorem c3853a01911ff3775 : Universal (edge c0c0bdf5b0ff89431) 22 :=
  LeafCertificates.relabel c0c0bdf5b0ff89431 PureSites.g2019 ([4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @PureSites.boundg2019) (by decide)

theorem cdd0ed187a47e2b5c : Universal (edge c464b28a37bf718db) 10 :=
  LeafCertificates.relabel c464b28a37bf718db NearLeaf.g11 ([0, 1, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem c35cefc8f7d02a547 : Universal (edge caa9c9026b4083faf) 11 :=
  LeafCertificates.relabel caa9c9026b4083faf PendantCases.g668 ([0, 1, 2, 3, 4, 7, 8, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg668) (by decide)

theorem c5f21a2c93a67ceb1 : Universal (edge c36122221287cc780) 14 :=
  LeafCertificates.relabel c36122221287cc780 PortBatch.g654 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg654) (by decide)

def s60cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 1 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s60coreCost t) (7-(r+2*t))

theorem c25a9037603b1b73b : Universal (edge cc7b2fc8f59b27a1d) 8 :=
  LeafCertificates.relabel cc7b2fc8f59b27a1d PortBatch.g655 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

def ca888b54d4b4d40a5 : Rooting (rev (edge cbce3ef89b4bfbb32)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 7, 1, 10, 10]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c4f197f92eecb5a5e : Rooting (rev (edge c006ccae94c73a2f8)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 7, 1, 10, 10, 0]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c3a8b612b29e940d7 : Rooting (rev (edge c25aba550ec47c7db)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 9, 9, 0, 13, 13]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def cdd39ea55b72a6d6f : Rooting (rev (edge c180e0aa2381605e2)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 9, 9, 0, 13, 13, 9]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem c2a20703efe88c003 : Universal (edge cf3c3a2fd95644579) 13 :=
  LeafCertificates.relabel cf3c3a2fd95644579 PureSites.g2326 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2326) (by decide)

def ceeeb3c146b3006d2 : Rooting (rev (edge c659635ffe56ba946)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 6, 0, 9, 9, 9, 0, 13, 13, 9, 9, 9, 9, 9]).get,([0, 1, 2, 3, 3, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

theorem cc477453f8cda689b : Universal (edge c8e8309f8fbb5dc40) 14 :=
  LeafCertificates.relabel c8e8309f8fbb5dc40 PendantCorners08.g58 ([8, 7, 9, 10, 0, 1, 11, 12, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg58) (by decide)

def s61cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 1 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s61coreCost t) (7-(r+2*t))

theorem c937b1ad215f22fba : Universal (edge c0d58b0047afa316c) 22 :=
  LeafCertificates.relabel c0d58b0047afa316c PureSites.g1988 ([4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @PureSites.boundg1988) (by decide)

theorem c1b85e4e5df010a65 : Universal (edge c2e9b5fd03f6d96d6) 8 :=
  LeafCertificates.relabel c2e9b5fd03f6d96d6 PureSites.g100 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg100) (by decide)

theorem c5ef40d599607f237 : Universal (edge cc1509bef98ba4390) 12 :=
  LeafCertificates.relabel cc1509bef98ba4390 PortBatch.g661 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

def s62cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s62coreCost t) (7-(r+2*t))

theorem cb77041e96293f01a : Universal (edge c7f578606e729406e) 14 :=
  LeafCertificates.relabel c7f578606e729406e PendantCases.g46 ([0, 9, 4, 5, 6, 7, 1, 2, 3, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg46) (by decide)

def s63cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s63coreCost t) (6-(r+2*t))

theorem c2ee88236f3f73a0a : Universal (edge cf417885147281d3b) 5 :=
  LeafCertificates.relabel cf417885147281d3b PilotChildren.g356 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

theorem cdceb848094bfca27 : Universal (edge c5eaf0ad9fad65f84) 16 :=
  LeafCertificates.relabel c5eaf0ad9fad65f84 PureSites.g98 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg98) (by decide)

theorem c559803b87cacc065 : Universal (edge c3c20389219e32a13) 10 :=
  LeafCertificates.relabel c3c20389219e32a13 PendantCases.g791 ([0, 8, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg791) (by decide)

theorem c80b6f7baed8355ee : Universal (edge cce5f57d04f31530a) 8 :=
  LeafCertificates.relabel cce5f57d04f31530a PureSites.g184 ([3, 4, 2, 1, 5, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg184) (by decide)

theorem cd4907061754bfdd4 : Universal (edge cf3dc52c31c874712) 12 :=
  LeafCertificates.relabel cf3dc52c31c874712 PendantCases.g140 ([1, 4, 5, 6, 7, 0, 2, 3, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg140) (by decide)

theorem ce8ac899ad691e13d : Universal (edge cdc398a7b494b2ed0) 12 :=
  LeafCertificates.relabel cdc398a7b494b2ed0 PendantCases.g777 ([0, 9, 1, 2, 3, 4, 7, 8, 6, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg777) (by decide)

theorem cb2f83ade5197e711 : Universal (edge c4469407df8c75129) 8 :=
  LeafCertificates.relabel c4469407df8c75129 PendantCases.g889 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg889) (by decide)

theorem c01eea3afafba0e0f : Universal (edge c5b615ec0f1fa707d) 13 :=
  LeafCertificates.relabel c5b615ec0f1fa707d PendantCases.g871 ([0, 9, 1, 2, 3, 4, 7, 8, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg871) (by decide)

theorem c4efb2e506fc0d29c : Universal (edge c2888bcf6e6f18c01) 10 :=
  LeafCertificates.relabel c2888bcf6e6f18c01 PureSites.g60 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg60) (by decide)

theorem c5e0b772ea3aaed8a : Universal (edge c5085bc0512a5bb9a) 16 :=
  LeafCertificates.relabel c5085bc0512a5bb9a PendantCases.g892 ([0, 10, 11, 3, 4, 5, 6, 1, 2, 8, 9, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg892) (by decide)

theorem cbd8d9a1d28866673 : Universal (edge cdfadbcff45dc3a9b) 8 :=
  LeafCertificates.relabel cdfadbcff45dc3a9b PureSites.g2241 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2241) (by decide)

def s64cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 1 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 1 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s64coreCost t) (7-(r+2*t))

theorem c6045d12d305a4899 : Universal (edge c7d1e23e8d6bdaf5b) 8 :=
  LeafCertificates.relabel c7d1e23e8d6bdaf5b PortBatch.g810 ([1, 2, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

theorem c74cb109414262532 : Universal (edge cdcf5ca9da29f047a) 5 :=
  LeafCertificates.relabel cdcf5ca9da29f047a PilotChildren.g356 ([1, 2, 0, 3, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

theorem cf9f08913b4d04cd5 : Universal (edge c8dd17d7cfb1ddff9) 8 :=
  LeafCertificates.relabel c8dd17d7cfb1ddff9 PendantCases.g651 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg651) (by decide)

theorem c8d992f94f161e4ca : Universal (edge c4fd3baf1e09c7347) 6 :=
  LeafCertificates.relabel c4fd3baf1e09c7347 ShortGaps.g184 ([1, 3, 0, 4, 5, 2]).get false (by decide) (by decide) (by exact @ShortGaps.boundg184) (by decide)

theorem c1a7f8c911d30f77d : Universal (edge cadc0969fbb94c103) 9 :=
  LeafCertificates.relabel cadc0969fbb94c103 PortBatch.g376 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

theorem c389939a9d3299b00 : Universal (edge cfdec669ec36d51ae) 7 :=
  LeafCertificates.relabel cfdec669ec36d51ae PureSites.g2328 ([0, 1, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg2328) (by decide)

theorem c7f9167af7ca7f251 : Universal (edge c88e96125ca056100) 11 :=
  LeafCertificates.relabel c88e96125ca056100 PortBatch.g390 ([1, 2, 5, 0, 6, 7, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg390) (by decide)

def s65cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s65coreCost t) (6-(r+2*t))

theorem cddde28e3ed9fe680 : Universal (edge cb3ea87e2ae84f397) 20 :=
  LeafCertificates.relabel cb3ea87e2ae84f397 PureSites.g1819 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PureSites.boundg1819) (by decide)

theorem c87f355a3fb1d1188 : Universal (edge c219548f665b0264b) 8 :=
  LeafCertificates.relabel c219548f665b0264b NearLeaf.g35 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg35) (by decide)

theorem cb140e1437fd9cd2e : Universal (edge c9c56a56a83cfa501) 12 :=
  LeafCertificates.relabel c9c56a56a83cfa501 PortBatch.g609 ([0, 6, 7, 8, 9, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg609) (by decide)

theorem c087e81648f67e15f : Universal (edge c4dab4577a36c5fb6) 18 :=
  LeafCertificates.relabel c4dab4577a36c5fb6 PureSites.g1858 ([1, 0, 7, 8, 9, 10, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1858) (by decide)

theorem cd74e419eb1bca3b1 : Universal (edge cfc9a430c853cc25d) 12 :=
  LeafCertificates.relabel cfc9a430c853cc25d PureSites.g171 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg171) (by decide)

theorem c7c8eb2f561e593d9 : Universal (edge c85e6f08a325808bb) 13 :=
  LeafCertificates.relabel c85e6f08a325808bb PortBatch.g607 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg607) (by decide)

theorem c8e2e57f0445fd208 : Universal (edge cbf76d690bf9c714c) 6 :=
  LeafCertificates.relabel cbf76d690bf9c714c PortBatch.g6 ([0, 1, 4, 3, 2, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg6) (by decide)

def s66cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 1 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 1 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s66coreCost t) (7-(r+2*t))

theorem cb5a683a040a31d0c : Universal (edge c8be1d2b965ac5d02) 11 :=
  LeafCertificates.relabel c8be1d2b965ac5d02 PureSites.g1292 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1292) (by decide)

theorem c97ac54a402d41e5f : Universal (edge c5f6f2b584a07bafa) 11 :=
  LeafCertificates.relabel c5f6f2b584a07bafa PureSites.g1450 ([0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1450) (by decide)

def cebefd92d04651337 : Rooting (rev (edge c320208c0cf08b23e)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5]).get,rfl,by decide,by decide,by decide⟩

def c6d7b77a09191fbb0 : Rooting (rev (edge cd6a555abd321da91)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11, 0]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 3]).get,rfl,by decide,by decide,by decide⟩

theorem cab9b366d634c4495 : Universal (edge cfc11065b2fe7718f) 11 :=
  LeafCertificates.relabel cfc11065b2fe7718f PureSites.g1720 ([6, 0, 1, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg1720) (by decide)

theorem c1f3af9dd038bea6e : Universal (edge c48d7ff0a65588e9a) 9 :=
  LeafCertificates.relabel c48d7ff0a65588e9a PureSites.g726 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg726) (by decide)

theorem cc8eaa9b50efa26e9 : Universal (edge ca76a4cfa60727b97) 10 :=
  LeafCertificates.relabel ca76a4cfa60727b97 PureSites.g1447 ([0, 1, 2, 3, 4, 5, 8, 7, 6, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1447) (by decide)

theorem c315adaebfe8bd689 : Universal (edge c42c1db516ec4aca8) 12 :=
  LeafCertificates.relabel c42c1db516ec4aca8 PureSites.g1844 ([9, 5, 6, 7, 8, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg1844) (by decide)

theorem cdb46ea3b6bbf91ce : Universal (edge c8ca7b0b01774fcc2) 13 :=
  LeafCertificates.relabel c8ca7b0b01774fcc2 PortBatch.g602 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg602) (by decide)

def s67cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 1 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s67coreCost t) (7-(r+2*t))

theorem c9de52e7865b88c98 : Universal (edge cfa0d9411e073e396) 10 :=
  LeafCertificates.relabel cfa0d9411e073e396 PureSites.g1337 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1337) (by decide)

theorem cc0215b7d77282d7a : Universal (edge c90e99525d9c31673) 11 :=
  LeafCertificates.relabel c90e99525d9c31673 PureSites.g1551 ([0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1551) (by decide)

theorem cf7b807b42b010f4f : Universal (edge c9c516601f3a3b60e) 7 :=
  LeafCertificates.relabel c9c516601f3a3b60e PortPilot.g86 ([5, 4, 0, 1, 2, 3, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

theorem cda1f5a98141149ef : Universal (edge c27396d2ad60d9246) 3 :=
  LeafCertificates.relabel c27396d2ad60d9246 NearLeaf.g28 ([1, 2, 0]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

theorem ce3940088ab814865 : Universal (edge c582ae9482c476242) 8 :=
  LeafCertificates.relabel c582ae9482c476242 PilotChildren.g906 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg906) (by decide)

theorem cdf55df7c36a7df85 : Universal (edge c2fc372dfef73d205) 10 :=
  LeafCertificates.relabel c2fc372dfef73d205 PureSites.g1548 ([0, 1, 2, 3, 4, 5, 8, 7, 6, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1548) (by decide)

theorem c8bd1ec2905fee7db : Universal (edge cc90c45517e6d82d8) 12 :=
  LeafCertificates.relabel cc90c45517e6d82d8 PortBatch.g754 ([0, 3, 2, 1, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg754) (by decide)

theorem cd419a4c725c3e08e : Universal (edge ceb550e87f3891e59) 7 :=
  LeafCertificates.relabel ceb550e87f3891e59 PortBatch.g675 ([2, 1, 0, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg675) (by decide)

theorem cf9cbc18aea842fd6 : Universal (edge ccd9446f012d0df66) 9 :=
  LeafCertificates.relabel ccd9446f012d0df66 ShortGaps.g488 ([1, 2, 0, 3, 7, 4, 5, 6]).get false (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem c5a33ff8fc5c85b1c : Universal (edge cedf3f532e55bdb6f) 7 :=
  LeafCertificates.relabel cedf3f532e55bdb6f DeferredCases.g38 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem cb142fda6b4b1d587 : Universal (edge c75684073a7ae93f0) 12 :=
  LeafCertificates.relabel c75684073a7ae93f0 PilotChildren.g859 ([6, 7, 0, 1, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg859) (by decide)

def s68cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s68coreCost t) (7-(r+2*t))

theorem c40a0fc49f0a78677 : Universal (edge c27c76a3e73056bc9) 8 :=
  LeafCertificates.relabel c27c76a3e73056bc9 PureSites.g1778 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1778) (by decide)

def c6d38116b86184110 : Rooting (rev (edge c1a7514671493f7ae)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5]).get,rfl,by decide,by decide,by decide⟩

def c4bead2e43968916e : Rooting (rev (edge c67047de3d03fe05a)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11, 0]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 3]).get,rfl,by decide,by decide,by decide⟩

theorem cfad4b4f154018f3f : Universal (edge cdc11cbfe32f5d516) 8 :=
  LeafCertificates.relabel cdc11cbfe32f5d516 NearLeaf.g35 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg35) (by decide)

theorem c99a9f8544176cc6e : Universal (edge c460da45e61e1a88c) 9 :=
  LeafCertificates.relabel c460da45e61e1a88c PureSites.g2006 ([4, 5, 6, 3, 0, 1, 2, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2006) (by decide)

theorem c37f2ee7c0f690f4f : Universal (edge cc7707ae0641310ee) 8 :=
  LeafCertificates.relabel cc7707ae0641310ee PureSites.g1457 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1457) (by decide)

theorem ce68d37d6dfcee732 : Universal (edge c872db384c355feb9) 10 :=
  LeafCertificates.relabel c872db384c355feb9 PureSites.g137 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

theorem c193c5ed2eb6f96b2 : Universal (edge c0c40497ea900b62b) 12 :=
  LeafCertificates.relabel c0c40497ea900b62b PortBatch.g754 ([0, 3, 2, 1, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg754) (by decide)

def s69cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s69coreCost t) (5-(r+2*t))

theorem c3d6726c4a0cd3f0b : Universal (edge c5fa1991a316e0827) 13 :=
  LeafCertificates.relabel c5fa1991a316e0827 PureSites.g1792 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg1792) (by decide)

theorem ca03b222811f10a4d : Universal (edge c74b2f5a4970592bd) 7 :=
  LeafCertificates.relabel c74b2f5a4970592bd PilotChildren.g451 ([5, 0, 3, 4, 6, 2, 1]).get false (by decide) (by decide) (by exact @PilotChildren.boundg451) (by decide)

theorem cd2701dd5acf1a336 : Universal (edge c93dfae1086eb433d) 7 :=
  LeafCertificates.relabel c93dfae1086eb433d NearLeaf.g26 ([1, 6, 3, 2, 4, 5, 0]).get false (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

theorem c25efd0c4d5bf8701 : Universal (edge c4369372cb084ce0d) 8 :=
  LeafCertificates.relabel c4369372cb084ce0d PilotChildren.g862 ([4, 2, 1, 3, 0, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem c3eaa57b0f3ae2a5f : Universal (edge cb11abcded330090b) 11 :=
  LeafCertificates.relabel cb11abcded330090b PureSites.g2010 ([4, 5, 6, 7, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg2010) (by decide)

theorem cd983ae90e18fb8fc : Universal (edge cb4f21d04a25d75df) 13 :=
  LeafCertificates.relabel cb4f21d04a25d75df PortBatch.g602 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg602) (by decide)

theorem c54c75381e4bd54bb : Universal (edge c747456c520e9f640) 19 :=
  LeafCertificates.relabel c747456c520e9f640 PureSites.g1788 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1788) (by decide)

theorem c33218897806b1728 : Universal (edge c23b9a3001254fb0e) 6 :=
  LeafCertificates.relabel c23b9a3001254fb0e DeferredCases.g5 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

def s70cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s70coreCost t) (7-(r+2*t))

def c7c758d74aaad4dc0 : Rooting (rev (edge c6330b321cca013aa)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5]).get,rfl,by decide,by decide,by decide⟩

def cf960cf72790de270 : Rooting (rev (edge cc42ca786b99fb5d3)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11, 0]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c136229ee7d61bf70 : Universal (edge c67cb268483854c66) 9 :=
  LeafCertificates.relabel c67cb268483854c66 ShortGaps.g437 ([0, 6, 7, 2, 1, 3, 4, 5]).get true (by decide) (by decide) (by exact @ShortGaps.boundg437) (by decide)

def s71cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  max (s71coreCost t) (2-(r+2*t))

theorem c025cfeafa1b3ccf8 : Universal (edge ca4f68d3ed35a0fdd) 8 :=
  LeafCertificates.relabel ca4f68d3ed35a0fdd PureSites.g1073 ([7, 0, 1, 4, 3, 2, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1073) (by decide)

theorem ceb582b0e4f751a73 : Universal (edge c0684f665d1cc9ba7) 10 :=
  LeafCertificates.relabel c0684f665d1cc9ba7 PureSites.g1860 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1860) (by decide)

def s72cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  max (s72coreCost t) (1-(r+2*t))

def c3e912e47c3fe67de : Rooting (rev (edge c0cd89bf773dd9d39)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5]).get,rfl,by decide,by decide,by decide⟩

def c93005bea9db34f9a : Rooting (rev (edge c95f918821edce553)) :=
  ⟨2,([8, 2, 2, 2, 3, 4, 5, 5, 2, 1, 9, 10, 11, 0]).get,([2, 1, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 5, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c39f0592887931b73 : Universal (edge c0dc3fb5b27d5451c) 8 :=
  LeafCertificates.relabel c0dc3fb5b27d5451c PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem c5c6fc9ec6fd1f01d : Universal (edge c146d782ce532561f) 8 :=
  LeafCertificates.relabel c146d782ce532561f PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem cbb62327a5e3c133c : Universal (edge c55eac24a92150583) 10 :=
  LeafCertificates.relabel c55eac24a92150583 PureSites.g137 ([0, 2, 3, 4, 5, 6, 1]).get true (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

theorem c2f1422d9f2892cef : Universal (edge c9fbba62f0bd911ca) 10 :=
  LeafCertificates.relabel c9fbba62f0bd911ca PureSites.g136 ([0, 3, 4, 5, 6, 7, 1, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg136) (by decide)

def s73cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s73coreCost t) (7-(r+2*t))

theorem c692e1110c6817e6b : Universal (edge c5b2e08420dea69ba) 11 :=
  LeafCertificates.relabel c5b2e08420dea69ba PureSites.g2075 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem cede694a28c1905f5 : Universal (edge c5952b8f06a3386e1) 6 :=
  LeafCertificates.relabel c5952b8f06a3386e1 PureSites.g1059 ([1, 0, 2, 5, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1059) (by decide)

def s74cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s74coreCost t) (7-(r+2*t))

theorem c76e2a398403a8873 : Universal (edge c21a4600e4a95e77c) 11 :=
  LeafCertificates.relabel c21a4600e4a95e77c PureSites.g2010 ([2, 0, 3, 4, 5, 6, 7, 1]).get true (by decide) (by decide) (by exact @PureSites.boundg2010) (by decide)

theorem c05c94d1c03aafd60 : Universal (edge cd65cd50c3860a9c8) 11 :=
  LeafCertificates.relabel cd65cd50c3860a9c8 NearLeaf.g145 ([0, 1, 2, 3, 8, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

def s75cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s75coreCost t) (5-(r+2*t))

theorem c7bdcbedfb0520b01 : Universal (edge cf6cf3c810e8978c5) 7 :=
  LeafCertificates.relabel cf6cf3c810e8978c5 PureSites.g1088 ([1, 6, 4, 3, 2, 5, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1088) (by decide)

theorem cea3e5aa5c1e8f01d : Universal (edge ce3fc3c69db0fa508) 8 :=
  LeafCertificates.relabel ce3fc3c69db0fa508 PureSites.g1855 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1855) (by decide)

theorem ccbd6a97844f53b95 : Universal (edge c64e80e7652d79141) 4 :=
  LeafCertificates.relabel c64e80e7652d79141 DeferredCases.g49 ([1, 2, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem c9a2dc8b28e8a5a43 : Universal (edge ced1314a759860d6c) 10 :=
  LeafCertificates.relabel ced1314a759860d6c PortBatch.g865 ([5, 4, 6, 7, 8, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

def s76cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  max (s76coreCost t) (2-(r+2*t))

theorem c39f7206cd96ff950 : Universal (edge cbfebf234b80aa94c) 8 :=
  LeafCertificates.relabel cbfebf234b80aa94c PortBatch.g802 ([0, 1, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem cbd607e467676b81a : Universal (edge c38f1a31c6b2c3313) 9 :=
  LeafCertificates.relabel c38f1a31c6b2c3313 ShortGaps.g437 ([7, 2, 1, 0, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @ShortGaps.boundg437) (by decide)

theorem cce1850632a39c463 : Universal (edge c19db0833fa45682b) 9 :=
  LeafCertificates.relabel c19db0833fa45682b PendantCases.g400 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get true (by decide) (by decide) (by exact @PendantCases.boundg400) (by decide)

def s77cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  max (s77coreCost t) (2-(r+2*t))

theorem ccdf1e78ee0871bde : Universal (edge ce3334bcc963f9e1a) 9 :=
  LeafCertificates.relabel ce3334bcc963f9e1a PortBatch.g504 ([2, 1, 0, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

theorem c3a8be1aac247e24e : Universal (edge c3e84d0c8f9edcac5) 10 :=
  LeafCertificates.relabel c3e84d0c8f9edcac5 PortBatch.g297 ([1, 2, 7, 0, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg297) (by decide)

theorem c2ae317e3cb6dd258 : Universal (edge ca218ad3d050d0f62) 9 :=
  LeafCertificates.relabel ca218ad3d050d0f62 PortBatch.g504 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

theorem c5f7ad680810196ed : Universal (edge c3f82275f85baf926) 11 :=
  LeafCertificates.relabel c3f82275f85baf926 ShortGaps.g567 ([8, 1, 9, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @ShortGaps.boundg567) (by decide)

theorem c63a33365f080710b : Universal (edge c759cb88c4ac2401b) 16 :=
  LeafCertificates.relabel c759cb88c4ac2401b PendantCases.g399 ([1, 0, 6, 10, 7, 8, 9, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg399) (by decide)

theorem c8054fc39d14e2675 : Universal (edge ca8299d08494e788a) 12 :=
  LeafCertificates.relabel ca8299d08494e788a PortBatch.g837 ([1, 2, 0, 6, 7, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem c0de4af05f74c865d : Universal (edge c8ed3cd4dd1b22476) 15 :=
  LeafCertificates.relabel c8ed3cd4dd1b22476 PendantCases.g402 ([1, 0, 5, 9, 6, 7, 8, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg402) (by decide)

def s78cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s78coreCost t) (3-(r+2*t))

theorem c34788391d3fde4c6 : Universal (edge c9b7d455ca331f2e0) 10 :=
  LeafCertificates.relabel c9b7d455ca331f2e0 PortBatch.g298 ([1, 2, 0, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem c986ad66bea833be6 : Universal (edge cd67003f28db37f81) 9 :=
  LeafCertificates.relabel cd67003f28db37f81 DeferredCases.g16 ([0, 2, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem c3bcea2042a0cbdb3 : Universal (edge c3e3f381131bad79c) 10 :=
  LeafCertificates.relabel c3e3f381131bad79c NearLeaf.g21 ([0, 2, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

def s79cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  max (s79coreCost t) (4-(r+2*t))

theorem c5da1d496950dc23e : Universal (edge c29c0fc0179659de3) 10 :=
  LeafCertificates.relabel c29c0fc0179659de3 PureSites.g1860 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1860) (by decide)

theorem c10b1b0a4fdb22f29 : Universal (edge cce9e6d6b97e3d710) 6 :=
  LeafCertificates.relabel cce9e6d6b97e3d710 PortBatch.g245 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem c05841b0a6f9009b5 : Universal (edge ce89b310cf4de7a71) 5 :=
  LeafCertificates.relabel ce89b310cf4de7a71 PortPilot.g20 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

theorem cade0ca7a9ce47ae3 : Universal (edge cce9d9fbcc9fea0b3) 7 :=
  LeafCertificates.relabel cce9d9fbcc9fea0b3 PilotChildren.g830 ([4, 0, 1, 2, 3, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg830) (by decide)

theorem c36c455d8397eec03 : Universal (edge c9620313ca8167100) 7 :=
  LeafCertificates.relabel c9620313ca8167100 PortBatch.g116 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem c48176b4e9ebc1a81 : Universal (edge c85f9ca39581e588f) 4 :=
  LeafCertificates.relabel c85f9ca39581e588f DeferredCases.g56 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

def c98f3407b0a5b808b : Rooting (edge ce4a5a5184621c090) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c8e33560128c0143b : Rooting (edge c1f5fb94cba736e0c) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1]).get,rfl,by decide,by decide,by decide⟩

def c4343665cddcfefd9 : Rooting (edge c7825e7aa141c55e7) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cbe1c19ec4ca955ce : Rooting (edge c14d5d2c6b7060f3e) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cd6c31c05aeab062e : Rooting (edge cce583d5e4a072bf9) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem cc0408e9c402fb505 : Universal (edge c5d3ece7086089b35) 6 :=
  LeafCertificates.relabel c5d3ece7086089b35 NearLeaf.g44 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem c4ab3b615f1312168 : Universal (edge c9b2ff02428da58ae) 10 :=
  LeafCertificates.relabel c9b2ff02428da58ae PendantCases.g35 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem c246e1305b4a1a7eb : Universal (edge ccb016dcb01cc54ac) 7 :=
  LeafCertificates.relabel ccb016dcb01cc54ac PortBatch.g116 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem c23201c7552ffed74 : Universal (edge c4f8ca969f8b3048e) 11 :=
  LeafCertificates.relabel c4f8ca969f8b3048e PureSites.g724 ([9, 4, 5, 6, 7, 8, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg724) (by decide)

theorem c7dda298d66cc9dcf : Universal (edge cb0be90afd7de38c6) 9 :=
  LeafCertificates.relabel cb0be90afd7de38c6 PilotChildren.g190 ([2, 1, 0, 8, 7, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PilotChildren.boundg190) (by decide)

theorem cda8cfbaf5a7bc89b : Universal (edge c649e31816363f340) 9 :=
  LeafCertificates.relabel c649e31816363f340 PortBatch.g114 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

def s80cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  max (s80coreCost t) (2-(r+2*t))

theorem c96391770de80fb56 : Universal (edge c235ddb5fda4db6e5) 10 :=
  LeafCertificates.relabel c235ddb5fda4db6e5 PendantCorners06.g121 ([4, 2, 3, 1, 0, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg121) (by decide)

def s81cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  max (s81coreCost t) (2-(r+2*t))

theorem cbb14a10011d92a8e : Universal (edge c7418b8638e50187b) 12 :=
  LeafCertificates.relabel c7418b8638e50187b NearLeaf.g50 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

def caaf0c8c4fb384f46 : Rooting (rev (edge ceebb0ce537ee3fce)) :=
  ⟨1,([8, 1, 1, 2, 3, 3, 3, 3, 1, 8, 9, 9, 9]).get,([2, 0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c0020cf5a4a9e339a : Rooting (rev (edge cba75ec42f1c4323b)) :=
  ⟨1,([8, 1, 1, 2, 3, 3, 3, 3, 1, 8, 9, 9, 9, 0]).get,([2, 0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c437c99f72ec7b96f : Universal (edge cbb020daf01315505) 6 :=
  LeafCertificates.relabel cbb020daf01315505 NearLeaf.g44 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem ced59253a0d0dcff9 : Universal (edge c78febd9713e5c33f) 5 :=
  LeafCertificates.relabel c78febd9713e5c33f PortPilot.g20 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

theorem ce71252f8a17526e0 : Universal (edge c0b5cf7f34cdb975b) 11 :=
  LeafCertificates.relabel c0b5cf7f34cdb975b PendantCases.g825 ([6, 7, 8, 9, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg825) (by decide)

def s82cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  max (s82coreCost t) (4-(r+2*t))

def c5a05fcc954896896 : Rooting (edge c5c2e604e1bdeb4d0) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c58ba32395a700b42 : Rooting (edge cc26a78ad84def58f) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1]).get,rfl,by decide,by decide,by decide⟩

def c5bed1ffdeff76f70 : Rooting (edge c185c5b9627047de6) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c5aa32bb4bf4aca13 : Rooting (edge cb53cffc34e167650) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c17ae9b3fe9642423 : Rooting (edge c6a577295c16666f4) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def ce82468cf6e6b7670 : Rooting (edge c5ce0a99813ba8fe5) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0, 0, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c36f2cfe7848d4514 : Rooting (edge c27984160dd5f37ec) :=
  ⟨0,([0, 8, 1, 2, 3, 3, 3, 3, 0, 8, 9, 9, 9, 0, 0, 0, 0, 0, 0]).get,([0, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 3, 3, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem cf78efd0c486059aa : Universal (edge c5daeac4089fd81ee) 12 :=
  LeafCertificates.relabel c5daeac4089fd81ee PendantCorners06.g140 ([6, 5, 0, 7, 8, 9, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg140) (by decide)

theorem ca05060e7d26ee74b : Universal (edge cc2c7d9966935c922) 10 :=
  LeafCertificates.relabel cc2c7d9966935c922 PortBatch.g341 ([2, 1, 0, 7, 8, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem c70d6364228014dba : Universal (edge cb0e7f9356d7c98d0) 8 :=
  LeafCertificates.relabel cb0e7f9356d7c98d0 PortPilot.g56 ([2, 1, 0, 7, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg56) (by decide)

theorem cf48ffc352d2dee45 : Universal (edge c99f6924414232da2) 8 :=
  LeafCertificates.relabel c99f6924414232da2 PortPilot.g50 ([1, 0, 7, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg50) (by decide)

theorem c669a38dd1c50710c : Universal (edge c08759f282c1dbacb) 5 :=
  LeafCertificates.relabel c08759f282c1dbacb PilotChildren.g739 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PilotChildren.boundg739) (by decide)

theorem c41c728c5cac2c9ea : Universal (edge ce2cf8ccfe7830c1a) 7 :=
  LeafCertificates.relabel ce2cf8ccfe7830c1a NearLeaf.g26 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

theorem c6bc2b9de2c93835e : Universal (edge ccc1c5c3c4f71e44e) 7 :=
  LeafCertificates.relabel ccc1c5c3c4f71e44e PortPilot.g9 ([0, 6, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem cd9997b353834b01a : Universal (edge cba87f8a1fc62bbfc) 15 :=
  LeafCertificates.relabel cba87f8a1fc62bbfc PortBatch.g883 ([6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @PortBatch.boundg883) (by decide)

theorem cb8fff46f7486317f : Universal (edge cec1359e39048f509) 13 :=
  LeafCertificates.relabel cec1359e39048f509 PortBatch.g872 ([5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PortBatch.boundg872) (by decide)

theorem c4290e4d02ebf907d : Universal (edge c13a5d9e4fd7078ac) 11 :=
  LeafCertificates.relabel c13a5d9e4fd7078ac PortBatch.g863 ([4, 0, 1, 2, 3, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg863) (by decide)

theorem cfb9851b0abb871e2 : Universal (edge c81425fbea29841c8) 9 :=
  LeafCertificates.relabel c81425fbea29841c8 PureSites.g1247 ([2, 1, 0, 8, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1247) (by decide)

theorem c5e2b6e45808c67ed : Universal (edge c706dacb6dcbc2327) 8 :=
  LeafCertificates.relabel c706dacb6dcbc2327 PortBatch.g130 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

theorem c11837a728005c3b2 : Universal (edge c47b123dab269f91c) 14 :=
  LeafCertificates.relabel c47b123dab269f91c PureSites.g838 ([6, 0, 1, 2, 3, 4, 5, 8, 7, 9, 10, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg838) (by decide)

theorem ce215103f0d4d36a8 : Universal (edge c775fde462fef990b) 13 :=
  LeafCertificates.relabel c775fde462fef990b PureSites.g843 ([5, 0, 1, 2, 3, 4, 7, 6, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg843) (by decide)

theorem cee0ca1973c1e7dca : Universal (edge c32f4c0b5199b0679) 11 :=
  LeafCertificates.relabel c32f4c0b5199b0679 PortBatch.g339 ([2, 1, 0, 8, 9, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg339) (by decide)

theorem cc053756b97b1a85b : Universal (edge c5dae421eaf3b478d) 7 :=
  LeafCertificates.relabel c5dae421eaf3b478d PortPilot.g9 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem c5469954f58b6c5c1 : Universal (edge cadb4510d8b66d46a) 9 :=
  LeafCertificates.relabel cadb4510d8b66d46a PortPilot.g43 ([2, 1, 0, 8, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortPilot.boundg43) (by decide)

theorem c46cd48831e1680e9 : Universal (edge ce987a30f7a1627b5) 9 :=
  LeafCertificates.relabel ce987a30f7a1627b5 PortBatch.g410 ([2, 0, 1, 7, 4, 3, 5, 6, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg410) (by decide)

theorem cc90c4c6322bc7026 : Universal (edge c9b6a1b49c1629df0) 6 :=
  LeafCertificates.relabel c9b6a1b49c1629df0 PilotChildren.g1043 ([4, 0, 1, 3, 5, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg1043) (by decide)

theorem c0486646b884ede90 : Universal (edge c729482c3ff892f6c) 16 :=
  LeafCertificates.relabel c729482c3ff892f6c CatalogMixed.g70 ([6, 0, 1, 2, 3, 4, 5, 8, 7, 9, 10, 12, 11]).get false (by decide) (by decide) (by exact @CatalogMixed.boundg70) (by decide)

theorem c2b6a5ffee43bc0b1 : Universal (edge cfef31d6414493502) 9 :=
  LeafCertificates.relabel cfef31d6414493502 ShortGaps.g488 ([1, 2, 3, 0, 4, 5, 7, 6]).get false (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem c5def3ae868d4c506 : Universal (edge c960b37a2c10805e6) 10 :=
  LeafCertificates.relabel c960b37a2c10805e6 PortBatch.g329 ([3, 0, 1, 2, 5, 4, 6, 7, 9, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg329) (by decide)

def s83cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  max (s83coreCost t) (4-(r+2*t))

def s84cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s84coreCost t) (3-(r+2*t))

def c18aba984de67931d : Rooting (rev (edge c6963e48a245fb5f0)) :=
  ⟨1,([8, 1, 1, 2, 3, 3, 3, 3, 1, 8, 9, 9, 9]).get,([2, 0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def cf552f37fe8fc17f0 : Rooting (rev (edge c871bba69dfb8c2fc)) :=
  ⟨1,([8, 1, 1, 2, 3, 3, 3, 3, 1, 8, 9, 9, 9, 0]).get,([2, 0, 1, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c1ae442e77287909e : Universal (edge cd5e3a2d7d1e22c18) 10 :=
  LeafCertificates.relabel cd5e3a2d7d1e22c18 PilotChildren.g462 ([7, 0, 1, 2, 8, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PilotChildren.boundg462) (by decide)

theorem c98d4bdf4b0f6ca03 : Universal (edge cc9dc57262c63ba76) 9 :=
  LeafCertificates.relabel cc9dc57262c63ba76 PureSites.g1637 ([0, 1, 2, 3, 4, 6, 5, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg1637) (by decide)

theorem c1400d8c64c5301c9 : Universal (edge cf2d76d73a83d5267) 7 :=
  LeafCertificates.relabel cf2d76d73a83d5267 PortBatch.g257 ([4, 0, 1, 2, 3, 6, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

theorem ccbea9087631b00c0 : Universal (edge c1708dcde7368a0ed) 4 :=
  LeafCertificates.relabel c1708dcde7368a0ed NearLeaf.g36 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg36) (by decide)

def s85cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s85coreCost t) (5-(r+2*t))

def s86cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s86coreCost t) (7-(r+2*t))

def s87cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s87coreCost t) (6-(r+2*t))

def s88cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s88coreCost t) (5-(r+2*t))

def s89cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s89coreCost t) (5-(r+2*t))

def s90cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s90coreCost t) (5-(r+2*t))

def s91cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s91coreCost t) (5-(r+2*t))

theorem c1408257861494725 : Universal (edge c85b5959cb4b0478d) 11 :=
  LeafCertificates.relabel c85b5959cb4b0478d PendantCorners08.g56 ([0, 3, 4, 5, 6, 7, 8, 9, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg56) (by decide)

theorem c7cd8a866a08c68cb : Universal (edge ce82213ce79caf717) 10 :=
  LeafCertificates.relabel ce82213ce79caf717 NearLeaf.g59 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1]).get true (by decide) (by decide) (by exact @NearLeaf.boundg59) (by decide)

theorem c8103cfe653c6aa22 : Universal (edge cdcdf9acba074a3f5) 10 :=
  LeafCertificates.relabel cdcdf9acba074a3f5 PendantCases.g35 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def s92cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s92coreCost t) (5-(r+2*t))

def s93cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s93coreCost t) (5-(r+2*t))

def s94cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s94coreCost t) (5-(r+2*t))

theorem ca20811b7eaf2f95b : Universal (edge cccd066a6520e3343) 22 :=
  LeafCertificates.relabel cccd066a6520e3343 PureSites.g2207 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg2207) (by decide)

theorem c9b08c4bfd7b93897 : Universal (edge c5f3a6e7123b3aa24) 8 :=
  LeafCertificates.relabel c5f3a6e7123b3aa24 PortBatch.g619 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg619) (by decide)

theorem c1d4e9e59cd744e91 : Universal (edge cb0c07b33c59199a0) 20 :=
  LeafCertificates.relabel cb0c07b33c59199a0 PureSites.g2203 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg2203) (by decide)

theorem c28f1205d3b3c9e32 : Universal (edge c767e3e2cfe3bc60c) 16 :=
  LeafCertificates.relabel c767e3e2cfe3bc60c PureSites.g2194 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2194) (by decide)

def s95cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s95coreCost t) (7-(r+2*t))

theorem c2b47d0dc708b7aa6 : Universal (edge c83f94773871d9189) 13 :=
  LeafCertificates.relabel c83f94773871d9189 PureSites.g116 ([1, 0, 8, 7, 9, 10, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg116) (by decide)

theorem cdcd64b9ce917145b : Universal (edge cc561539182b4e514) 13 :=
  LeafCertificates.relabel cc561539182b4e514 PureSites.g116 ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg116) (by decide)

theorem cbe0ee765f64b51c7 : Universal (edge c5f1729087a8d2616) 24 :=
  LeafCertificates.relabel c5f1729087a8d2616 PureSites.g2280 ([12, 1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg2280) (by decide)

theorem caca007dcfda2921b : Universal (edge c7107f9469a55b303) 28 :=
  LeafCertificates.relabel c7107f9469a55b303 PureSites.g2289 ([7, 0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 8, 9]).get true (by decide) (by decide) (by exact @PureSites.boundg2289) (by decide)

theorem c2eef11a1728237c4 : Universal (edge c54e61aeab53a860b) 13 :=
  LeafCertificates.relabel c54e61aeab53a860b PureSites.g156 ([1, 0, 8, 7, 9, 10, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg156) (by decide)

def s96cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 1 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 1 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 1 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s96coreCost t) (7-(r+2*t))

def c0702729a00fc251c : Rooting (rev (edge cb65753d89cd7e614)) :=
  ⟨1,([3, 1, 1, 2, 3, 4, 4, 4, 1, 8, 9, 9, 9]).get,([3, 0, 1, 2, 3, 4, 4, 4, 1, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def cf12115b1ebc8c00e : Rooting (rev (edge cb8a5b2f20d243964)) :=
  ⟨1,([3, 1, 1, 2, 3, 4, 4, 4, 1, 8, 9, 9, 9, 0]).get,([3, 0, 1, 2, 3, 4, 4, 4, 1, 2, 3, 3, 3, 4]).get,rfl,by decide,by decide,by decide⟩

theorem c3325262c8130b6a2 : Universal (edge c439c5654ee90992a) 17 :=
  LeafCertificates.relabel c439c5654ee90992a NearLeaf.g100 ([1, 0, 8, 7, 9, 10, 12, 11, 13, 14, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg100) (by decide)

theorem c1c5e3c023ea9ac56 : Universal (edge c9d3f72ae8f0853bf) 10 :=
  LeafCertificates.relabel c9d3f72ae8f0853bf PendantCases.g35 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem c283a6fac97974e01 : Universal (edge c6f7dbd06a0444e06) 18 :=
  LeafCertificates.relabel c6f7dbd06a0444e06 NearLeaf.g144 ([1, 0, 8, 7, 9, 10, 12, 11, 13, 14, 2, 3, 4, 5, 6, 15]).get true (by decide) (by decide) (by exact @NearLeaf.boundg144) (by decide)

theorem c4022a609cfdeabef : Universal (edge ca454ed080ea2f379) 18 :=
  LeafCertificates.relabel ca454ed080ea2f379 NearLeaf.g136 ([1, 0, 8, 7, 9, 10, 12, 11, 13, 14, 2, 3, 4, 5, 6, 15]).get true (by decide) (by decide) (by exact @NearLeaf.boundg136) (by decide)

theorem c1dbb15e6b89d8a68 : Universal (edge c4c9061dec054df8a) 8 :=
  LeafCertificates.relabel c4c9061dec054df8a PureSites.g2360 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2360) (by decide)

theorem c5164ea1924a31920 : Universal (edge c5ea2dc64db39e99a) 15 :=
  LeafCertificates.relabel c5ea2dc64db39e99a PendantCorners08.g85 ([0, 1, 2, 8, 9, 5, 6, 7, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg85) (by decide)

theorem c674a25342f21412b : Universal (edge cf613af35664ffcfa) 19 :=
  LeafCertificates.relabel cf613af35664ffcfa PendantCorners08.g92 ([0, 1, 2, 3, 10, 6, 7, 8, 9, 4, 5, 11]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg92) (by decide)

def s97cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s97coreCost t) (6-(r+2*t))

def s98cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s98coreCost t) (6-(r+2*t))

theorem c3288660d199850b3 : Universal (edge cc229dd37c44c6120) 24 :=
  LeafCertificates.relabel cc229dd37c44c6120 PureSites.g2302 ([12, 1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg2302) (by decide)

theorem c104d9363c3609166 : Universal (edge c76d9d1fdd763d96f) 8 :=
  LeafCertificates.relabel c76d9d1fdd763d96f PortBatch.g130 ([0, 2, 1, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

theorem c0988648930beaf0f : Universal (edge cf5ac2ab26de0635f) 14 :=
  LeafCertificates.relabel cf5ac2ab26de0635f NearLeaf.g5 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg5) (by decide)

theorem c0950f176780bb2c0 : Universal (edge cfa37313da80b2958) 9 :=
  LeafCertificates.relabel cfa37313da80b2958 PortBatch.g614 ([6, 0, 1, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg614) (by decide)

theorem c59c29a2dc01626ad : Universal (edge cb35559de12c7923a) 15 :=
  LeafCertificates.relabel cb35559de12c7923a PureSites.g1939 ([7, 0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1939) (by decide)

theorem cf83bc73962f61579 : Universal (edge c8ac1357cbe1869c3) 8 :=
  LeafCertificates.relabel c8ac1357cbe1869c3 PureSites.g2241 ([5, 1, 0, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2241) (by decide)

theorem c2a0fe8097710f5bb : Universal (edge cd26479f091f151f0) 11 :=
  LeafCertificates.relabel cd26479f091f151f0 NearLeaf.g145 ([0, 1, 2, 3, 8, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem c9dce2a970873a9f6 : Universal (edge cacca419642a5e68c) 11 :=
  LeafCertificates.relabel cacca419642a5e68c NearLeaf.g137 ([8, 5, 4, 6, 7, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

theorem c7835a2243d65cc0c : Universal (edge cfab5c49132e2c085) 10 :=
  LeafCertificates.relabel cfab5c49132e2c085 PendantCorners09.g53 ([0, 4, 1, 2, 3, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg53) (by decide)

theorem c24a43152775a63cf : Universal (edge c806c62663f225da8) 13 :=
  LeafCertificates.relabel c806c62663f225da8 PendantCases.g95 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCases.boundg95) (by decide)

theorem c45938d458e7981d5 : Universal (edge c000912d4fe8ff89d) 12 :=
  LeafCertificates.relabel c000912d4fe8ff89d PendantCases.g131 ([6, 5, 7, 8, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg131) (by decide)

def s99cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 1 else
  if r=4 ∧ t=0 then 1 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 1 else
  if r=3 ∧ t=1 then 1 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 1 else
  if r=0 ∧ t=3 then 0 else
  max (s99coreCost t) (7-(r+2*t))

def c33b0a26ed8657322 : Rooting (rev (edge cdc777288a380af6f)) :=
  ⟨2,([2, 2, 2, 2, 3, 4, 4, 4, 1, 8, 9, 9, 9]).get,([1, 1, 0, 1, 2, 3, 3, 3, 2, 3, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

def c2f45ac6cd32a46b4 : Rooting (rev (edge c162e3e082bd36d94)) :=
  ⟨2,([2, 2, 2, 2, 3, 4, 4, 4, 1, 8, 9, 9, 9, 0]).get,([1, 1, 0, 1, 2, 3, 3, 3, 2, 3, 4, 4, 4, 2]).get,rfl,by decide,by decide,by decide⟩

def s100cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s100coreCost t) (6-(r+2*t))

theorem cfaa11b25c83774c6 : Universal (edge cacadf4376a871832) 10 :=
  LeafCertificates.relabel cacadf4376a871832 PendantCases.g35 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

def c6a33652dae7b8c8f : Rooting (rev (edge c6614460aec0e55fa)) :=
  ⟨2,([12, 2, 2, 2, 3, 4, 4, 4, 2, 8, 8, 8, 1]).get,([3, 1, 0, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def cf8abc97330803274 : Rooting (rev (edge c0a80169343902394)) :=
  ⟨2,([12, 2, 2, 2, 3, 4, 4, 4, 2, 8, 8, 8, 1, 0]).get,([3, 1, 0, 1, 2, 3, 3, 3, 1, 2, 2, 2, 2, 4]).get,rfl,by decide,by decide,by decide⟩

theorem c85eb94d402e37782 : Universal (edge c4bf4c48ec4d993d8) 13 :=
  LeafCertificates.relabel c4bf4c48ec4d993d8 PortBatch.g485 ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg485) (by decide)

def s101cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s101coreCost t) (5-(r+2*t))

theorem c3f063347db3f83ef : Universal (edge c371e9bae887f7830) 11 :=
  LeafCertificates.relabel c371e9bae887f7830 PureSites.g2075 ([0, 1, 2, 3, 4, 6, 5, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem c51014f9d8e81afeb : Universal (edge cb3c2f40b2161a444) 24 :=
  LeafCertificates.relabel cb3c2f40b2161a444 PureSites.g2094 ([8, 6, 0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2094) (by decide)

theorem c1836d1de866b6c22 : Universal (edge ce412a31304370f66) 15 :=
  LeafCertificates.relabel ce412a31304370f66 PendantCases.g566 ([6, 1, 2, 0, 3, 4, 11, 5, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PendantCases.boundg566) (by decide)

def s102cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 1 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 1 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 1 else
  if r=2 ∧ t=2 then 0 else
  max (s102coreCost t) (7-(r+2*t))

def ce551e2b57c11c1bd : Rooting (edge cf45443fe03eecaba) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5]).get,rfl,by decide,by decide,by decide⟩

def c87aa2034fe7d3e39 : Rooting (edge cabb4644066951b19) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1]).get,rfl,by decide,by decide,by decide⟩

def cd2ac2e108c46aee6 : Rooting (edge cfedf74541141dc0c) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c1ff616580a499bb1 : Rooting (edge c476e847888e5c1cd) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cf9ab6c959a3c3058 : Rooting (edge cdce26aa2de7acdc0) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cb39ec8451a082894 : Rooting (edge c54186c6a82a91327) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cc2515e5562dd95ec : Rooting (edge c02ad1052d6ddb8f2) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c29ae540e87601fc0 : Rooting (edge cf76d18bc537257ff) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def ced5e4c48d6e67103 : Rooting (edge c65075708f734b5b4) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c4a9abfdbbc4e1a56 : Rooting (edge c981513f4f4be01aa) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem c71a3618f4a27a9d5 : Universal (edge cac25d19084c7a1f3) 12 :=
  LeafCertificates.relabel cac25d19084c7a1f3 PendantCorners06.g140 ([5, 0, 7, 8, 9, 6, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg140) (by decide)

theorem c9f4fcc92d1426a6a : Universal (edge cf5632e1bb56aa90b) 10 :=
  LeafCertificates.relabel cf5632e1bb56aa90b PendantCorners06.g121 ([2, 1, 0, 5, 6, 7, 4, 3]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg121) (by decide)

theorem cb3f12bccd8d8bfc8 : Universal (edge c301488107154d758) 9 :=
  LeafCertificates.relabel c301488107154d758 PendantCorners07.g48 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

theorem cfbd4e2a6dc68c2ae : Universal (edge cb5581dd5a5477c77) 11 :=
  LeafCertificates.relabel cb5581dd5a5477c77 NearLeaf.g145 ([0, 1, 2, 3, 8, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem c8603679d4dc3a059 : Universal (edge c62965b8e2c7d74d7) 11 :=
  LeafCertificates.relabel c62965b8e2c7d74d7 AllSeventy.g141 ([7, 0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @AllSeventy.boundg141) (by decide)

theorem cffb4e382d23e24c4 : Universal (edge cfa124b6ca429b179) 8 :=
  LeafCertificates.relabel cfa124b6ca429b179 PortBatch.g130 ([0, 1, 2, 3, 4, 6, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

theorem c0a26b75b6c6a53a9 : Universal (edge c17f32bc926614d44) 6 :=
  LeafCertificates.relabel c17f32bc926614d44 NearLeaf.g44 ([5, 0, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem ce1e57452953bc6db : Universal (edge cc9b342c6a5994905) 6 :=
  LeafCertificates.relabel cc9b342c6a5994905 PortBatch.g105 ([5, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

theorem c2ef08a4fb8eb5687 : Universal (edge c4eafed978825b594) 12 :=
  LeafCertificates.relabel c4eafed978825b594 PureSites.g452 ([0, 4, 5, 7, 8, 9, 10, 1, 2, 3, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg452) (by decide)

theorem c27f054235d06bcd4 : Universal (edge c35e35df2879ba257) 12 :=
  LeafCertificates.relabel c35e35df2879ba257 PureSites.g772 ([0, 4, 5, 7, 8, 9, 10, 1, 2, 3, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg772) (by decide)

theorem c3887bd46fdd8d8c0 : Universal (edge cb3f94e0cb203d394) 10 :=
  LeafCertificates.relabel cb3f94e0cb203d394 NearLeaf.g148 ([0, 1, 4, 5, 6, 7, 2, 3, 8]).get true (by decide) (by decide) (by exact @NearLeaf.boundg148) (by decide)

def s103cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 1 else
  if r=4 ∧ t=0 then 1 else
  if r=5 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s103coreCost t) (7-(r+2*t))

theorem ccb0a444d8fac8776 : Universal (edge c4c0f2f15f3e78e60) 7 :=
  LeafCertificates.relabel c4c0f2f15f3e78e60 NearLeaf.g26 ([6, 0, 1, 3, 2, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

theorem c96cb1afc67101be1 : Universal (edge c11f0cd5e15ae5cd9) 8 :=
  LeafCertificates.relabel c11f0cd5e15ae5cd9 PortBatch.g619 ([6, 5, 0, 2, 1, 3, 4, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg619) (by decide)

theorem cae7a8b90c40856cb : Universal (edge ca24d3cf57f767099) 9 :=
  LeafCertificates.relabel ca24d3cf57f767099 PureSites.g1557 ([6, 0, 1, 2, 3, 4, 5, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg1557) (by decide)

theorem cb6d2cec1f92adbf9 : Universal (edge cf9e51154440d5a8e) 8 :=
  LeafCertificates.relabel cf9e51154440d5a8e PortBatch.g901 ([1, 4, 0, 5, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

theorem cdd3802a7ae7397f7 : Universal (edge cc501c2174f8d5983) 10 :=
  LeafCertificates.relabel cc501c2174f8d5983 PureSites.g1106 ([2, 0, 1, 5, 6, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg1106) (by decide)

theorem c16fbc3e4c67d8a26 : Universal (edge c6b1cd4ace2d27a7f) 11 :=
  LeafCertificates.relabel c6b1cd4ace2d27a7f PureSites.g2075 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem c03a587cda1922bd4 : Universal (edge c374ea804dc5f61e8) 10 :=
  LeafCertificates.relabel c374ea804dc5f61e8 DeferredCases.g95 ([2, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg95) (by decide)

theorem c9aa29730e8345beb : Universal (edge cbf2b5a4d7d21c3f7) 10 :=
  LeafCertificates.relabel cbf2b5a4d7d21c3f7 PortBatch.g898 ([1, 5, 0, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

theorem c18939614f8401a43 : Universal (edge c022065b67ed3d127) 12 :=
  LeafCertificates.relabel c022065b67ed3d127 PureSites.g1104 ([2, 0, 1, 6, 7, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1104) (by decide)

theorem c3dda2763781a6e5d : Universal (edge c1a9df543aa35038f) 12 :=
  LeafCertificates.relabel c1a9df543aa35038f LeafTrials.g41 ([0, 1, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @LeafTrials.boundg41) (by decide)

theorem c19cba792a7100095 : Universal (edge c1812c95664419352) 8 :=
  LeafCertificates.relabel c1812c95664419352 PilotChildren.g862 ([4, 5, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem c8ab1494ae5d00ea0 : Universal (edge ce59e31847e1f653d) 8 :=
  LeafCertificates.relabel ce59e31847e1f653d PortBatch.g644 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg644) (by decide)

def s104cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 1 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s104coreCost t) (6-(r+2*t))

theorem ca11e5c6b4b05dd2c : Universal (edge c4647758bfd2e658d) 11 :=
  LeafCertificates.relabel c4647758bfd2e658d PortBatch.g623 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

def s105cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 1 else
  if r=4 ∧ t=0 then 1 else
  if r=5 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s105coreCost t) (6-(r+2*t))

theorem cec8fcd7eb4af990e : Universal (edge c08cf7cd95e9b61f8) 9 :=
  LeafCertificates.relabel c08cf7cd95e9b61f8 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

def c584beba82d5c2278 : Rooting (edge ccfa5e1d2d4340ace) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

def cd676f594e1921ba3 : Rooting (edge cbecc61c0543bf7a8) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1]).get,rfl,by decide,by decide,by decide⟩

def c55c8b2277ece4418 : Rooting (edge c68de8a2bc568ac26) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c3385a00d4b4e1ee9 : Rooting (edge cc9e087452b7c739e) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c0f3e855d94495a88 : Rooting (edge c9400684f23ed9a04) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c539b23435100b251 : Rooting (edge c529e594181ee676c) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cd2da273ac64d9899 : Rooting (edge cfa7495b5a2bb0110) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def ce40ab8b1cacd0f2f : Rooting (edge c1d2f68c714e83421) :=
  ⟨0,([0, 2, 0, 2, 1, 4, 5, 5, 5, 1, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0]).get,([0, 2, 1, 2, 3, 4, 5, 5, 5, 3, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem c9c0bc54dad6fb3a9 : Universal (edge c3b73152d7b43a685) 12 :=
  LeafCertificates.relabel c3b73152d7b43a685 PendantCorners06.g140 ([5, 0, 7, 8, 9, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg140) (by decide)

theorem c96d143afbb854af7 : Universal (edge ca949b90d7092ff8e) 11 :=
  LeafCertificates.relabel ca949b90d7092ff8e PendantCases.g403 ([8, 0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg403) (by decide)

def s106cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s106coreCost t) (5-(r+2*t))

theorem c57754b05da5eabd9 : Universal (edge c3825cea2b8351be3) 12 :=
  LeafCertificates.relabel c3825cea2b8351be3 PureSites.g2452 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PureSites.boundg2452) (by decide)

theorem c1e760ec4e646b969 : Universal (edge c2c3ea2bc4827f065) 10 :=
  LeafCertificates.relabel c2c3ea2bc4827f065 PendantCases.g35 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg35) (by decide)

theorem c0588ea3aa35d3def : Universal (edge cda72a46e75f1e7c7) 8 :=
  LeafCertificates.relabel cda72a46e75f1e7c7 PureSites.g413 ([1, 2, 3, 4, 5, 6, 7, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg413) (by decide)

theorem c5302852d8f0d7f6d : Universal (edge c2a87e7351c1c425f) 13 :=
  LeafCertificates.relabel c2a87e7351c1c425f PortBatch.g872 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg872) (by decide)

theorem c9cebb05787a7cf8e : Universal (edge c8c1e067174c1e735) 13 :=
  LeafCertificates.relabel c8c1e067174c1e735 PortBatch.g872 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg872) (by decide)

theorem c6f08fb225ee08877 : Universal (edge c3df3c67f7614113c) 13 :=
  LeafCertificates.relabel c3df3c67f7614113c PureSites.g843 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]).get true (by decide) (by decide) (by exact @PureSites.boundg843) (by decide)

theorem cdeb90fd4d9fa8816 : Universal (edge c9ab6b56db5221a5b) 14 :=
  LeafCertificates.relabel c9ab6b56db5221a5b PortBatch.g386 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @PortBatch.boundg386) (by decide)

def s107cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s107coreCost t) (5-(r+2*t))

theorem c68635c57cc5256da : Universal (edge c56218b167939a546) 10 :=
  LeafCertificates.relabel c56218b167939a546 PureSites.g1106 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1106) (by decide)

theorem ca2a5525ea1edc070 : Universal (edge c870a81ec22925dcc) 12 :=
  LeafCertificates.relabel c870a81ec22925dcc PureSites.g1104 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg1104) (by decide)

theorem cee75dd6e71030410 : Universal (edge c2864e79291f26a1a) 12 :=
  LeafCertificates.relabel c2864e79291f26a1a PureSites.g2492 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PureSites.boundg2492) (by decide)

theorem cfd9446e040424ea1 : Universal (edge c6351356dacc92184) 9 :=
  LeafCertificates.relabel c6351356dacc92184 PortBatch.g627 ([1, 2, 3, 0, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg627) (by decide)

theorem c330bc95f390e778f : Universal (edge c33c3500cd4fda069) 5 :=
  LeafCertificates.relabel c33c3500cd4fda069 PortBatch.g314 ([3, 0, 1, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

def cbb8e6848457f2b27 : Rooting (rev (edge c1a78fc991cb1faf1)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 3, 2, 1, 8, 9, 9, 9]).get,([1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c47bb828acd0876e4 : Rooting (rev (edge cccf4c8922b5b40aa)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 3, 2, 1, 8, 9, 9, 9, 0]).get,([1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 3, 3, 3, 2]).get,rfl,by decide,by decide,by decide⟩

theorem c31869f6022307aad : Universal (edge ccc14f942540ae23b) 10 :=
  LeafCertificates.relabel ccc14f942540ae23b DeferredCases.g95 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @DeferredCases.boundg95) (by decide)

theorem c035e804de7a8a7c9 : Universal (edge c51a3acbbfe495b08) 9 :=
  LeafCertificates.relabel c51a3acbbfe495b08 PilotChildren.g1037 ([5, 6, 0, 7, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg1037) (by decide)

theorem c6464bd309f979600 : Universal (edge cb0aa7ad72a220112) 8 :=
  LeafCertificates.relabel cb0aa7ad72a220112 PortBatch.g901 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

theorem cbab43efa971201d3 : Universal (edge c6c2f0f8fdbab302b) 10 :=
  LeafCertificates.relabel c6c2f0f8fdbab302b PortBatch.g898 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

theorem c46340451778c0918 : Universal (edge c6e4e53caf045bddd) 11 :=
  LeafCertificates.relabel c6e4e53caf045bddd PendantCorners09.g47 ([0, 4, 1, 2, 3, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg47) (by decide)

theorem c3629954699ba29db : Universal (edge c3be75ff17527eed1) 9 :=
  LeafCertificates.relabel c3be75ff17527eed1 ShortGaps.g488 ([7, 2, 1, 3, 0, 4, 5, 6]).get true (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem c73f48c51dc1e7059 : Universal (edge c3958ed0c7c4c55b8) 10 :=
  LeafCertificates.relabel c3958ed0c7c4c55b8 PureSites.g1244 ([0, 1, 2, 3, 5, 4, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1244) (by decide)

theorem c9b48d91e8134eced : Universal (edge c214bbd60e575c6b8) 10 :=
  LeafCertificates.relabel c214bbd60e575c6b8 ShortGaps.g529 ([1, 2, 3, 4, 5, 6, 7, 0]).get true (by decide) (by decide) (by exact @ShortGaps.boundg529) (by decide)

theorem ce4d2fe54cb92eddb : Universal (edge cbaa3a73d15b3d9fb) 8 :=
  LeafCertificates.relabel cbaa3a73d15b3d9fb PortBatch.g946 ([4, 0, 1, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg946) (by decide)

theorem ce52ffe5885599508 : Universal (edge c27a4ec0385c36106) 13 :=
  LeafCertificates.relabel c27a4ec0385c36106 PortBatch.g481 ([3, 0, 1, 2, 9, 4, 6, 7, 8, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg481) (by decide)

theorem c538a0360b9079dfb : Universal (edge c43e6937b63c4323d) 10 :=
  LeafCertificates.relabel c43e6937b63c4323d PendantCases.g848 ([3, 1, 0, 6, 7, 8, 2, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg848) (by decide)

theorem cf782aaed2339893e : Universal (edge cf64d3869f8cdd647) 8 :=
  LeafCertificates.relabel cf64d3869f8cdd647 PendantCases.g852 ([3, 1, 0, 6, 7, 2, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg852) (by decide)

def s108cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  max (s108coreCost t) (6-(r+2*t))

theorem c18a047d44d580572 : Universal (edge c9c26324fd1f6da96) 22 :=
  LeafCertificates.relabel c9c26324fd1f6da96 PureSites.g2089 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg2089) (by decide)

def s109cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s109coreCost t) (7-(r+2*t))

def c1b7cacbf70e645fb : Rooting (rev (edge cc60b2f5b8d8b9aa1)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 1, 9, 9, 9]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c8a82281b63ab5b08 : Rooting (rev (edge cef1c0d1c0ec343e5)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 1, 9, 9, 9, 0]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c163be440caa22eec : Rooting (rev (edge cd969ad7c89f13183)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 0, 8, 8, 8, 0, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def s110cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s110coreCost t) (5-(r+2*t))

def s111cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s111coreCost t) (5-(r+2*t))

theorem c13b89d0832e50336 : Universal (edge c7d3793fbc659d49c) 22 :=
  LeafCertificates.relabel c7d3793fbc659d49c PureSites.g2114 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg2114) (by decide)

def s112cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s112coreCost t) (7-(r+2*t))

def cfc654e6c46f476fe : Rooting (rev (edge c1bffe8f9399f2c9d)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 1, 9, 9, 9]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def cba5e7d04d0164b65 : Rooting (rev (edge c279004feed9e4eda)) :=
  ⟨1,([1, 1, 1, 2, 3, 3, 1, 6, 7, 1, 9, 9, 9, 0]).get,([1, 0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def c59f838d0379f7617 : Rooting (rev (edge cd13cf47032ea45a0)) :=
  ⟨0,([0, 0, 1, 2, 2, 0, 5, 6, 0, 8, 8, 8, 0, 12, 12, 12]).get,([0, 1, 2, 3, 3, 1, 2, 3, 1, 2, 2, 2, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def s113cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s113coreCost t) (5-(r+2*t))

def s114cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s114coreCost t) (5-(r+2*t))

def s115cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s115coreCost t) (7-(r+2*t))

def s116cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s116coreCost t) (5-(r+2*t))

def s117cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s117coreCost t) (5-(r+2*t))

def s118cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=5 ∧ t=0 then 0 else
  if r=6 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=3 ∧ t=1 then 0 else
  if r=4 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s118coreCost t) (7-(r+2*t))

theorem ca5fd04957c74b691 : Universal (edge c1b8797878f9e271b) 8 :=
  LeafCertificates.relabel c1b8797878f9e271b PureSites.g146 ([0, 6, 5, 7, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg146) (by decide)

theorem cb0b81ea3972c5fb6 : Universal (edge cd6b3bea3e63dab15) 6 :=
  LeafCertificates.relabel cd6b3bea3e63dab15 PureSites.g1059 ([3, 4, 0, 1, 2, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1059) (by decide)

theorem cf4e0e638a089971a : Universal (edge c76a081ff19f086aa) 10 :=
  LeafCertificates.relabel c76a081ff19f086aa PendantCases.g647 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg647) (by decide)

theorem c0d636af7dc855773 : Universal (edge c1d3bf4afc1eb090a) 6 :=
  LeafCertificates.relabel c1d3bf4afc1eb090a PortBatch.g389 ([2, 3, 0, 4, 5, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

theorem cdcd52c108bd490ec : Universal (edge c1cf44db3e6b4d9d3) 9 :=
  LeafCertificates.relabel c1cf44db3e6b4d9d3 PortBatch.g822 ([2, 3, 4, 0, 5, 6, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg822) (by decide)

theorem ca8f4a9039a8aec6b : Universal (edge c7989d36c5bb90aec) 8 :=
  LeafCertificates.relabel c7989d36c5bb90aec PureSites.g2552 ([1, 0, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2552) (by decide)

theorem cad5192428dbb40c2 : Universal (edge c8fc00645ff91fe24) 5 :=
  LeafCertificates.relabel c8fc00645ff91fe24 PortBatch.g518 ([3, 0, 1, 2, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

theorem c6c2cd987e5156018 : Universal (edge cbfff363b87756f8b) 5 :=
  LeafCertificates.relabel cbfff363b87756f8b PortBatch.g350 ([4, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem cc97cc3c648d9a0b2 : Universal (edge ca16297da4a5f5cfb) 9 :=
  LeafCertificates.relabel ca16297da4a5f5cfb PilotChildren.g66 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PilotChildren.boundg66) (by decide)

def s119cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s119coreCost t) (5-(r+2*t))

def s120cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s120coreCost t) (5-(r+2*t))

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

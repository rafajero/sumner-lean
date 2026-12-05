import Sumner_EqualScore
import Sumner_LastMixedCounts
import Sumner_LeafTrials
import Sumner_NearPieces
import Sumner_PilotChildren01
import Sumner_PilotChildren02
import Sumner_PilotChildren06
import Sumner_PilotChildren07
import Sumner_PilotChildren10
import Sumner_PilotChildren12
import Sumner_PilotChildren17
import Sumner_PilotChildren19
import Sumner_PilotChildren20
import Sumner_PilotChildren21
import Sumner_PilotChildren22
import Sumner_PilotChildren23
import Sumner_PilotChildren27
import Sumner_PortCases01
import Sumner_PortCases02
import Sumner_PortCases03
import Sumner_PortCases04
import Sumner_PortCases05
import Sumner_PortCases06
import Sumner_PortCases07
import Sumner_PortCases08
import Sumner_PortCases09
import Sumner_PortCases10
import Sumner_PortCases11
import Sumner_PortCases12
import Sumner_PortCases13
import Sumner_PortCases14
import Sumner_PortCases15
import Sumner_PortCases16
import Sumner_PortPilotPieces
import Sumner_PureSites01
import Sumner_PureSites02
import Sumner_PureSites03
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05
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
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x02
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer12x01
import Sumner_ShortGapsLayer03x01
import Sumner_ShortGapsLayer04x01
import Sumner_ShortGapsLayer06x01Part04
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_Thirteen
import Sumner_TwoPivotBases

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c7227043c9b76d235 : Universal (edge c506505ea77394bb5) 0 :=
  LeafCertificates.relabel c506505ea77394bb5 DeferredCases.g7 ([]).get false (by decide) (by decide) (by exact @DeferredCases.boundg7) (by decide)

theorem c7a9b827b73cf5980 : Universal (edge cf6e31052a120d75e) 2 :=
  LeafCertificates.relabel cf6e31052a120d75e DeferredCases.g3 ([1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

theorem cf09d72626eac73c7 : Universal (edge cc841fc8549029d44) 9 :=
  LeafCertificates.relabel cc841fc8549029d44 PortBatch.g704 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg704) (by decide)

theorem c81d90627482e3008 : Universal (edge c65efccb4bcdfd319) 22 :=
  LeafCertificates.relabel c65efccb4bcdfd319 PureSites.g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg43) (by decide)

theorem ce3ccd51c0f0b29af : Universal (edge ce9a9fe1773e586bb) 8 :=
  LeafCertificates.relabel ce9a9fe1773e586bb DeferredCases.g20 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem cad6b16d14ebaaee9 : Universal (edge c6908af8c87dfe9b6) 4 :=
  LeafCertificates.relabel c6908af8c87dfe9b6 DeferredCases.g49 ([0, 1, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem c7f8593e858921f92 : Universal (edge ce7bd925f4973ffca) 4 :=
  LeafCertificates.relabel ce7bd925f4973ffca PortPilot.g29 ([3, 1, 2, 0]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem c16dbeef4c2d2253e : Universal (edge cccf63f9c6254f23a) 7 :=
  LeafCertificates.relabel cccf63f9c6254f23a PureSites.g2131 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg2131) (by decide)

theorem c702a2437bd6fe094 : Universal (edge c61c0e340bc2fa168) 5 :=
  LeafCertificates.relabel c61c0e340bc2fa168 PilotChildren.g854 ([1, 3, 4, 0, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

theorem cc08c759421f57f75 : Universal (edge c4038fb9b25c265fd) 4 :=
  LeafCertificates.relabel c4038fb9b25c265fd DeferredCases.g17 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg17) (by decide)

theorem c6d00bc8e9f395056 : Universal (edge ccd5fc972f10e9e6f) 8 :=
  LeafCertificates.relabel ccd5fc972f10e9e6f PilotChildren.g862 ([1, 4, 5, 0, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem ca9cbab1207f1d0da : Universal (edge c75da4cf3b9d04d9d) 6 :=
  LeafCertificates.relabel c75da4cf3b9d04d9d DeferredCases.g48 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg48) (by decide)

theorem c325193a0b9b86059 : Universal (edge c73b40f3da7f5724d) 8 :=
  LeafCertificates.relabel c73b40f3da7f5724d DeferredCases.g45 ([2, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem c446cc96bbc4b7064 : Universal (edge c3e2c7fa60d5aaeb4) 6 :=
  LeafCertificates.relabel c3e2c7fa60d5aaeb4 DeferredCases.g6 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem c23283b870e88006f : Universal (edge c333a878e83ea8d96) 3 :=
  LeafCertificates.relabel c333a878e83ea8d96 DeferredCases.g4 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg4) (by decide)

theorem cb3db5e66d76a9991 : Universal (edge c5c222a4a1bdc2cc5) 11 :=
  LeafCertificates.relabel c5c222a4a1bdc2cc5 PilotChildren.g861 ([1, 5, 6, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg861) (by decide)

theorem c3eef0a523e3176b9 : Universal (edge c61d4082b5969a1c0) 7 :=
  LeafCertificates.relabel c61d4082b5969a1c0 NearLeaf.g81 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg81) (by decide)

theorem c0438b30a0b68fe7b : Universal (edge ca62d18ca48b3dfa8) 4 :=
  LeafCertificates.relabel ca62d18ca48b3dfa8 DeferredCases.g49 ([0, 1, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

theorem c3eac7d81e22cfc6b : Universal (edge c23c160a343dda29e) 5 :=
  LeafCertificates.relabel c23c160a343dda29e LeafTrials.g4 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @LeafTrials.boundg4) (by decide)

theorem cd06fbaed28e3fe49 : Universal (edge c4781a4657d72e7b6) 1 :=
  LeafCertificates.relabel c4781a4657d72e7b6 DeferredCases.g8 ([0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg8) (by decide)

theorem c3ce7e2d578d5b7e1 : Universal (edge c610b7f39ce6e06a1) 6 :=
  LeafCertificates.relabel c610b7f39ce6e06a1 LeafTrials.g31 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @LeafTrials.boundg31) (by decide)

theorem c05e2d8f6662d9e7a : Universal (edge c66fe8c4eedcf99b7) 12 :=
  LeafCertificates.relabel c66fe8c4eedcf99b7 LeafTrials.g30 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @LeafTrials.boundg30) (by decide)

theorem c9edb29620848f7a9 : Universal (edge ca69b09987aa01ac7) 5 :=
  LeafCertificates.relabel ca69b09987aa01ac7 PilotChildren.g356 ([3, 0, 4, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

theorem cd3753819a5643d71 : Universal (edge cd350978868b6fc07) 10 :=
  LeafCertificates.relabel cd350978868b6fc07 NearLeaf.g149 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg149) (by decide)

theorem ca23a9b4b51ea91c3 : Universal (edge ced185cbadceea35b) 20 :=
  LeafCertificates.relabel ced185cbadceea35b PureSites.g40 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg40) (by decide)

theorem c9a42a21c55c730d0 : Universal (edge c8fc51f7eb37c7936) 7 :=
  LeafCertificates.relabel c8fc51f7eb37c7936 PortBatch.g641 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg641) (by decide)

theorem c4e779bf0a02d3a83 : Universal (edge c7fad7dbefe3c57fe) 14 :=
  LeafCertificates.relabel c7fad7dbefe3c57fe PortBatch.g639 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg639) (by decide)

theorem ca55cf2462b51fe6b : Universal (edge c0ac2352b3caf5ecb) 8 :=
  LeafCertificates.relabel c0ac2352b3caf5ecb PendantCases.g116 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg116) (by decide)

theorem c7296313d02fa6288 : Universal (edge c2173d6f991883e70) 16 :=
  LeafCertificates.relabel c2173d6f991883e70 PendantCases.g119 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCases.boundg119) (by decide)

theorem c60bb4394bdb7f8aa : Universal (edge c24ffee5d32aab04e) 9 :=
  linear c24ffee5d32aab04e ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get (by decide) (by decide)

theorem c066a270a282d42d0 : Universal (edge c39922b1b82fd3bdd) 6 :=
  LeafCertificates.relabel c39922b1b82fd3bdd DeferredCases.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem cfc391206943aea8b : Universal (edge ce626dbab01b6386f) 10 :=
  LeafCertificates.relabel ce626dbab01b6386f PureSites.g1860 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1860) (by decide)

theorem c834a1ebfbea65086 : Universal (edge caa9b670edd814cb1) 6 :=
  LeafCertificates.relabel caa9b670edd814cb1 DeferredCases.g6 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem ce0210bc8b73c4767 : Universal (edge c64c3b569669177af) 16 :=
  LeafCertificates.relabel c64c3b569669177af PureSites.g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg8) (by decide)

theorem c9ead967d090b4657 : Universal (edge cbcdbc32905eeba56) 8 :=
  LeafCertificates.relabel cbcdbc32905eeba56 PortBatch.g119 ([5, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem ccc703347109a2ab0 : Universal (edge c7f26bb9220e70106) 8 :=
  LeafCertificates.relabel c7f26bb9220e70106 DeferredCases.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem cf85807a9c359c955 : Universal (edge c9b864fd615b544d6) 10 :=
  LeafCertificates.relabel c9b864fd615b544d6 PortBatch.g298 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem c33502228f278a7e3 : Universal (edge c7517c4eb6b9365ab) 10 :=
  LeafCertificates.relabel c7517c4eb6b9365ab LeafTrials.g2 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @LeafTrials.boundg2) (by decide)

theorem c6c42a963d26568b1 : Universal (edge c754bb933599995cc) 12 :=
  LeafCertificates.relabel c754bb933599995cc PendantCorners07.g5 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg5) (by decide)

theorem cc9f72d394a53c4be : Universal (edge c69d8d0d152c89ee5) 12 :=
  LeafCertificates.relabel c69d8d0d152c89ee5 LeafTrials.g30 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @LeafTrials.boundg30) (by decide)

theorem cae352701552748f8 : Universal (edge c31a315bceec507b8) 14 :=
  LeafCertificates.relabel c31a315bceec507b8 PendantCorners59.g3 ([8, 0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCorners59.boundg3) (by decide)

theorem cc8b27ec988f3f5f0 : Universal (edge c014a5221047c15a2) 14 :=
  LeafCertificates.relabel c014a5221047c15a2 PortBatch.g639 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg639) (by decide)

theorem c7e73200665bfb237 : Universal (edge ce2faf9a766b8b1cc) 4 :=
  LeafCertificates.relabel ce2faf9a766b8b1cc DeferredCases.g56 ([1, 2, 3, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem c30a81c0e10b8ef08 : Universal (edge cab09b8411fb99fe2) 7 :=
  LeafCertificates.relabel cab09b8411fb99fe2 DeferredCases.g38 ([0, 2, 3, 4, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem c11ab24de65d1e436 : Universal (edge c42e61edf586c36ee) 9 :=
  LeafCertificates.relabel c42e61edf586c36ee PortBatch.g114 ([6, 0, 1, 3, 4, 5, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem cc5ecbedd8b054a9b : Universal (edge ca282e1e1c9e3dbd2) 9 :=
  LeafCertificates.relabel ca282e1e1c9e3dbd2 DeferredCases.g16 ([0, 2, 3, 4, 1, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem c80bea6bbc2f52a85 : Universal (edge c310b72a808fa5a12) 11 :=
  LeafCertificates.relabel c310b72a808fa5a12 PendantCorners61.g12 ([7, 0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg12) (by decide)

theorem cb03968306f208b9c : Universal (edge c7ee418bb889beef0) 11 :=
  LeafCertificates.relabel c7ee418bb889beef0 LeafTrials.g25 ([0, 1, 2, 3, 6, 4, 5]).get true (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem cd4413e77056e9739 : Universal (edge c1c9b04fb126f54b5) 14 :=
  LeafCertificates.relabel c1c9b04fb126f54b5 PendantCorners61.g3 ([8, 0, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners61.boundg3) (by decide)

theorem c5386fa7250073d7f : Universal (edge c7f27ef9b1f26ba5f) 13 :=
  LeafCertificates.relabel c7f27ef9b1f26ba5f PendantCases.g663 ([1, 2, 3, 4, 0, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg663) (by decide)

theorem c66696e2a5746efc7 : Universal (edge c50c47ec4eaf2916f) 3 :=
  LeafCertificates.relabel c50c47ec4eaf2916f DeferredCases.g82 ([0, 2, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

theorem c00bf53ba099cc5a6 : Universal (edge c5eb790c0a359e931) 5 :=
  LeafCertificates.relabel c5eb790c0a359e931 PilotChildren.g356 ([0, 3, 4, 1, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg356) (by decide)

theorem cbfca1ddaeeb0cd98 : Universal (edge c52f71ffa3a6dcd08) 9 :=
  LeafCertificates.relabel c52f71ffa3a6dcd08 PortBatch.g379 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c1e45bf5eb5e505dd : Universal (edge c85638d6edbb9e72d) 12 :=
  LeafCertificates.relabel c85638d6edbb9e72d PendantCorners59.g26 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners59.boundg26) (by decide)

theorem c3c9adf61a4170915 : Universal (edge c2be4a491bcf37cda) 11 :=
  LeafCertificates.relabel c2be4a491bcf37cda ShortGaps.g370 ([1, 0, 2, 3, 5, 6, 4]).get false (by decide) (by decide) (by exact @ShortGaps.boundg370) (by decide)

theorem c916d74d489969eaa : Universal (edge c68516c0079f9991c) 15 :=
  LeafCertificates.relabel c68516c0079f9991c PendantCorners62.g3 ([8, 0, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PendantCorners62.boundg3) (by decide)

theorem cf7b5129eaf284fbc : Universal (edge c0b149af1820c471a) 13 :=
  LeafCertificates.relabel c0b149af1820c471a PendantCases.g761 ([1, 2, 3, 4, 0, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem ce286e3f8a4c58088 : Universal (edge c5b727fbeb391d1b6) 4 :=
  LeafCertificates.relabel c5b727fbeb391d1b6 DeferredCases.g81 ([1, 3, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

theorem cdc2b1b079392c4a9 : Universal (edge c318e866e782d32cc) 2 :=
  LeafCertificates.relabel c318e866e782d32cc DeferredCases.g42 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg42) (by decide)

theorem c6db91dd1c4e01146 : Universal (edge c44ae488a339a02af) 5 :=
  LeafCertificates.relabel c44ae488a339a02af DeferredCases.g96 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg96) (by decide)

theorem ca56b91a581e8b1a1 : Universal (edge cdc02e8a138f99634) 11 :=
  LeafCertificates.relabel cdc02e8a138f99634 PendantCases.g671 ([1, 0, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

def s0cost (r t : ℕ) : ℕ :=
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
  max (s0coreCost t) (7-(r+2*t))

theorem c8cff768b06400518 : Universal (edge c366448f46e251a0f) 8 :=
  LeafCertificates.relabel c366448f46e251a0f PendantCorners06.g118 ([1, 4, 2, 3, 0, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg118) (by decide)

theorem cdfe05334106083d7 : Universal (edge cfee68efde3edd3ee) 7 :=
  LeafCertificates.relabel cfee68efde3edd3ee DeferredCases.g38 ([2, 0, 3, 4, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem c80a51097c71a9617 : Universal (edge ccd3011e1eedcd993) 7 :=
  LeafCertificates.relabel ccd3011e1eedcd993 PilotChildren.g16 ([1, 4, 2, 3, 0, 5, 6]).get true (by decide) (by decide) (by exact @PilotChildren.boundg16) (by decide)

theorem c91d0390aa50a4736 : Universal (edge c4d3165d8f67e434b) 9 :=
  LeafCertificates.relabel c4d3165d8f67e434b PortBatch.g443 ([5, 0, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg443) (by decide)

theorem c7ef576e8d13563da : Universal (edge ca7041f2c8a3cbc40) 6 :=
  LeafCertificates.relabel ca7041f2c8a3cbc40 DeferredCases.g6 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg6) (by decide)

theorem c2f9d8ef204ba4834 : Universal (edge c553b67c107158e2d) 10 :=
  LeafCertificates.relabel c553b67c107158e2d PortBatch.g843 ([5, 0, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg843) (by decide)

theorem c315f60ccaf713ddd : Universal (edge c268885c99a142c13) 14 :=
  LeafCertificates.relabel c268885c99a142c13 PortBatch.g456 ([5, 0, 7, 6, 8, 9, 10, 11, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg456) (by decide)

theorem cf0dde4db00570c81 : Universal (edge c383e005e8275dc53) 4 :=
  LeafCertificates.relabel c383e005e8275dc53 PortBatch.g8 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem c1c5ee0802e87ff1c : Universal (edge c8a85bc6b166aad13) 3 :=
  LeafCertificates.relabel c8a85bc6b166aad13 DeferredCases.g82 ([2, 1, 0]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

theorem cf2724b11122df1dd : Universal (edge c805514dab86ebca0) 9 :=
  LeafCertificates.relabel c805514dab86ebca0 PortBatch.g413 ([1, 2, 3, 4, 5, 6, 7, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg413) (by decide)

theorem c80f8e8cdc42d3ef9 : Universal (edge ccef46bd642a7dd90) 7 :=
  LeafCertificates.relabel ccef46bd642a7dd90 PortPilot.g9 ([0, 2, 1, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem c4eb2fe246159ecb2 : Universal (edge c15005782d876e80c) 7 :=
  LeafCertificates.relabel c15005782d876e80c DeferredCases.g41 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

theorem cf4cdbd5453829a84 : Universal (edge ce90845e19bfecaba) 9 :=
  LeafCertificates.relabel ce90845e19bfecaba PortBatch.g379 ([1, 4, 5, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c7d34b03f9e30e6e4 : Universal (edge c1a48f1b686abdd7d) 9 :=
  LeafCertificates.relabel c1a48f1b686abdd7d PendantCorners06.g115 ([1, 5, 0, 6, 7, 8, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg115) (by decide)

theorem c8ae81825e19911f1 : Universal (edge c4cc4515291faf45c) 6 :=
  LeafCertificates.relabel c4cc4515291faf45c DeferredCases.g5 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

theorem ccbba85686712a455 : Universal (edge c47e2d0547d3e2241) 9 :=
  LeafCertificates.relabel c47e2d0547d3e2241 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c37811534caf2bf82 : Universal (edge c787104f1e021caa1) 4 :=
  LeafCertificates.relabel c787104f1e021caa1 DeferredCases.g56 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem cc4ca54c393a4fdc9 : Universal (edge c61a612f02b0a291d) 9 :=
  LeafCertificates.relabel c61a612f02b0a291d PortBatch.g320 ([0, 2, 1, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

theorem cc8a9b671cf9a385c : Universal (edge c4ec1157a6664140f) 14 :=
  LeafCertificates.relabel c4ec1157a6664140f PendantCorners21.g19 ([5, 3, 0, 4, 10, 1, 2, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners21.boundg19) (by decide)

theorem cdf41f31248abcc32 : Universal (edge cd4bbee10674ae58e) 10 :=
  LeafCertificates.relabel cd4bbee10674ae58e PendantCorners06.g110 ([1, 6, 0, 7, 8, 9, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCorners06.boundg110) (by decide)

theorem c1057f8b03740d9da : Universal (edge ce51b0ce0605b4b46) 12 :=
  LeafCertificates.relabel ce51b0ce0605b4b46 PortBatch.g878 ([5, 2, 1, 3, 4, 0, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

theorem c07cc31e9cd866b65 : Universal (edge c75b1898cd97c73b4) 12 :=
  LeafCertificates.relabel c75b1898cd97c73b4 DeferredCases.g29 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg29) (by decide)

theorem c7e69aaa690b49892 : Universal (edge c211d59f30c23d57f) 8 :=
  LeafCertificates.relabel c211d59f30c23d57f PortBatch.g129 ([0, 7, 1, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg129) (by decide)

theorem cb9ea8b28f7e03af2 : Universal (edge c1fbf6d32ad0cb882) 2 :=
  LeafCertificates.relabel c1fbf6d32ad0cb882 DeferredCases.g3 ([0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg3) (by decide)

theorem ca97c916f33657259 : Universal (edge c1bfffbc6989ed8e9) 10 :=
  LeafCertificates.relabel c1bfffbc6989ed8e9 PortBatch.g898 ([1, 0, 5, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

theorem ca9ef93ae91eea65e : Universal (edge c67adb43a3ecbafbe) 11 :=
  LeafCertificates.relabel c67adb43a3ecbafbe PendantCases.g403 ([0, 5, 4, 6, 7, 8, 1, 2, 3]).get false (by decide) (by decide) (by exact @PendantCases.boundg403) (by decide)

theorem c4924387f000d8301 : Universal (edge ccca6300e5c5c69a7) 8 :=
  LeafCertificates.relabel ccca6300e5c5c69a7 PilotChildren.g5 ([1, 5, 0, 6, 7, 2, 3, 4]).get true (by decide) (by decide) (by exact @PilotChildren.boundg5) (by decide)

theorem c7556c2d1b9dac0b8 : Universal (edge ca5a3b1f6964e64dc) 7 :=
  LeafCertificates.relabel ca5a3b1f6964e64dc PilotChildren.g16 ([1, 4, 0, 5, 6, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg16) (by decide)

theorem c5f9e6bbbea052238 : Universal (edge c1e665034cd873664) 8 :=
  LeafCertificates.relabel c1e665034cd873664 PortBatch.g652 ([4, 0, 1, 2, 3, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem c96a43e456a0e89a4 : Universal (edge c21d6b4b6e2e72874) 10 :=
  LeafCertificates.relabel c21d6b4b6e2e72874 LeafTrials.g2 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @LeafTrials.boundg2) (by decide)

theorem c96cbd331ea4ef735 : Universal (edge cb68b9144b7df1f59) 8 :=
  LeafCertificates.relabel cb68b9144b7df1f59 PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem ce0df8079467457e1 : Universal (edge c478d2d7ffba39726) 10 :=
  LeafCertificates.relabel c478d2d7ffba39726 TwoPivotBases.g35 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @TwoPivotBases.boundg35) (by decide)

theorem c5b32524c17597c1a : Universal (edge c67f1266d0389573c) 8 :=
  LeafCertificates.relabel c67f1266d0389573c PortBatch.g119 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem c2f6b88546a6ef308 : Universal (edge ccfe9346a89f10f18) 6 :=
  LeafCertificates.relabel ccfe9346a89f10f18 DeferredCases.g5 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

theorem cbee8c4e48e8a5ed5 : Universal (edge ce9d727a18d356f07) 8 :=
  LeafCertificates.relabel ce9d727a18d356f07 PilotChildren.g773 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

theorem c9b6a241e05f7eb8d : Universal (edge cedb8498f95b3d5f6) 9 :=
  LeafCertificates.relabel cedb8498f95b3d5f6 PortBatch.g379 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c2613efaaccf20418 : Universal (edge c9e0fb56f4179bd4a) 7 :=
  LeafCertificates.relabel c9e0fb56f4179bd4a DeferredCases.g38 ([2, 0, 3, 4, 1]).get true (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem cd3695ce7d3f15f66 : Universal (edge c98ee5b1f634cb4c9) 11 :=
  LeafCertificates.relabel c98ee5b1f634cb4c9 NearLeaf.g137 ([0, 1, 2, 3, 8, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

theorem c618d781b38d4758d : Universal (edge ca7bc7c21df64a2e4) 10 :=
  LeafCertificates.relabel ca7bc7c21df64a2e4 NearLeaf.g11 ([0, 1, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem c1f0ec62fca637b92 : Universal (edge ce39ffe278cdf5c90) 10 :=
  LeafCertificates.relabel ce39ffe278cdf5c90 PendantCorners09.g54 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners09.boundg54) (by decide)

theorem c8093528725d77c9c : Universal (edge c113db37addc48a26) 8 :=
  LeafCertificates.relabel c113db37addc48a26 DeferredCases.g45 ([1, 2, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem c003a3b72ec96ef02 : Universal (edge c5653410f4c615d03) 7 :=
  LeafCertificates.relabel c5653410f4c615d03 DeferredCases.g38 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem ce139e66214446db1 : Universal (edge c04eae945e7341ca4) 9 :=
  LeafCertificates.relabel c04eae945e7341ca4 DeferredCases.g16 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem ca9dfafb454a489f3 : Universal (edge cc962598e67cba5dd) 7 :=
  LeafCertificates.relabel cc962598e67cba5dd PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem cff31f263d2c416e6 : Universal (edge c99800dba04a44897) 14 :=
  LeafCertificates.relabel c99800dba04a44897 PendantCorners16.g10 ([1, 0, 2, 10, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCorners16.boundg10) (by decide)

theorem c5689e53e620f07d4 : Universal (edge c14d678227d752826) 12 :=
  LeafCertificates.relabel c14d678227d752826 PendantCases.g131 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg131) (by decide)

theorem caebbbf057151104b : Universal (edge ca5bec1138296904f) 11 :=
  LeafCertificates.relabel ca5bec1138296904f NearLeaf.g145 ([4, 5, 6, 7, 1, 0, 2, 3, 8]).get false (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem c447d511931adee0e : Universal (edge c34c77c07615c167f) 11 :=
  LeafCertificates.relabel c34c77c07615c167f LeafTrials.g25 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem c28996717f1746e3a : Universal (edge cf731efb19ad8ba0a) 9 :=
  LeafCertificates.relabel cf731efb19ad8ba0a PortBatch.g379 ([1, 4, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem cc9c127fc02313018 : Universal (edge ca3f1085d8f1fb053) 12 :=
  LeafCertificates.relabel ca3f1085d8f1fb053 PendantCases.g679 ([0, 7, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg679) (by decide)

theorem c612683a61cb115b9 : Universal (edge c19633ef098dabc79) 10 :=
  LeafCertificates.relabel c19633ef098dabc79 TwoPivotBases.g35 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @TwoPivotBases.boundg35) (by decide)

theorem ccd8f16fece71c851 : Universal (edge c39caae397c2c9934) 13 :=
  LeafCertificates.relabel c39caae397c2c9934 PendantCases.g199 ([3, 1, 4, 5, 2, 0, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCases.boundg199) (by decide)

theorem ccfd5fc90d96a6b87 : Universal (edge ce6349589dc73793d) 8 :=
  LeafCertificates.relabel ce6349589dc73793d PortBatch.g304 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem cf58f8c6cbc32c1ec : Universal (edge cee3c96502aa3d2e4) 7 :=
  LeafCertificates.relabel cee3c96502aa3d2e4 PortBatch.g352 ([1, 2, 0, 4, 5, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

theorem c989e59834a0227f8 : Universal (edge c1f233e29c2149a6e) 5 :=
  LeafCertificates.relabel c1f233e29c2149a6e PortBatch.g350 ([4, 1, 2, 3, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem cbedee8a6c28e5492 : Universal (edge ca5d6bb71c98a3190) 7 :=
  LeafCertificates.relabel ca5d6bb71c98a3190 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

theorem c21a15633ecf9bde6 : Universal (edge ce75d81ef3b194f21) 9 :=
  LeafCertificates.relabel ce75d81ef3b194f21 PortBatch.g379 ([4, 1, 0, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c0b33b5b9ce45c7c4 : Universal (edge c51a0a3267058d98f) 7 :=
  LeafCertificates.relabel c51a0a3267058d98f DeferredCases.g38 ([0, 2, 3, 4, 1]).get true (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem cf838c737b65dd255 : Universal (edge c0a3f7123356e7b85) 13 :=
  LeafCertificates.relabel c0a3f7123356e7b85 PortBatch.g485 ([8, 6, 9, 10, 5, 7, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg485) (by decide)

theorem cb438ffa1de7ecb49 : Universal (edge ca724998f4ebc30ab) 5 :=
  LeafCertificates.relabel ca724998f4ebc30ab NearLeaf.g142 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem c6481bdf32d24caf0 : Universal (edge c923fcbf2ce68e9d0) 12 :=
  LeafCertificates.relabel c923fcbf2ce68e9d0 PureSites.g1006 ([2, 1, 3, 4, 0, 6, 7, 8, 9, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1006) (by decide)

theorem c3dfc06965dec16b6 : Universal (edge c60b3a02bdbd89fef) 11 :=
  LeafCertificates.relabel c60b3a02bdbd89fef NearLeaf.g137 ([4, 5, 6, 7, 1, 0, 2, 3, 8]).get false (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

theorem c598919fcb9b399c4 : Universal (edge c511a5ca6a4649665) 9 :=
  LeafCertificates.relabel c511a5ca6a4649665 PortBatch.g504 ([6, 1, 0, 3, 4, 2, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

theorem c4e72d0e821e69696 : Universal (edge c4569a35b38c57727) 12 :=
  LeafCertificates.relabel c4569a35b38c57727 PendantCases.g778 ([0, 7, 1, 2, 3, 4, 6, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg778) (by decide)

theorem ca0b54bb3ea9f6453 : Universal (edge c34812bc153685eb6) 6 :=
  LeafCertificates.relabel c34812bc153685eb6 PortBatch.g306 ([0, 4, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem caf504c8456b2e142 : Universal (edge c76b95ea9798f1d77) 11 :=
  LeafCertificates.relabel c76b95ea9798f1d77 ShortGaps.g370 ([5, 1, 0, 2, 3, 6, 4]).get true (by decide) (by decide) (by exact @ShortGaps.boundg370) (by decide)

theorem c4728d7666d542efb : Universal (edge cb369f3a5b060e1a2) 9 :=
  LeafCertificates.relabel cb369f3a5b060e1a2 DeferredCases.g16 ([0, 2, 3, 4, 1, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem c7aa7feac9153c4c3 : Universal (edge c69a245bc518720fc) 15 :=
  LeafCertificates.relabel c69a245bc518720fc PureSites.g967 ([9, 7, 10, 11, 6, 8, 1, 2, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg967) (by decide)

theorem c9313e14dfd47b9ef : Universal (edge c7a683a3c729b1e65) 5 :=
  LeafCertificates.relabel c7a683a3c729b1e65 PortBatch.g350 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

def s1cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  max (s1coreCost t) (4-(r+2*t))

theorem c116491fdb235ff42 : Universal (edge c6b93e901acbd27d1) 9 :=
  LeafCertificates.relabel c6b93e901acbd27d1 PendantCorners07.g48 ([5, 0, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners07.boundg48) (by decide)

theorem ca4395e372c1e6fcc : Universal (edge c0b3103d0c9cb4ca6) 4 :=
  LeafCertificates.relabel c0b3103d0c9cb4ca6 PortPilot.g29 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

def s2cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  max (s2coreCost t) (1-(r+2*t))

theorem c1bbe805a5fc83a1c : Universal (edge c0c1f1d0a2aa76667) 8 :=
  LeafCertificates.relabel c0c1f1d0a2aa76667 PortBatch.g304 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem ce7085bf5e5bbef0b : Universal (edge cc1cf537898467fa6) 6 :=
  LeafCertificates.relabel cc1cf537898467fa6 PortBatch.g306 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

def c23be6cb1a886a00a : Rooting (edge c350199eada7b243b) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c2f2eddf33380cd86 : Rooting (edge c2794a974edbb8cfc) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1]).get,rfl,by decide,by decide,by decide⟩

def c144f3593bdd0c816 : Rooting (edge cdcf8e66381db622b) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c243881885d7b37f5 : Rooting (edge ce1a755a09778b274) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c93e1639f247eb5e8 : Rooting (edge cb9bcd5a176701399) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c5707a6300ca556cf : Rooting (edge c614228d4f4856820) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def ced7a68caeb482753 : Rooting (edge c0465587d2fa34738) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem ca04e64bfbba4213d : Universal (edge c661d4b856112264e) 7 :=
  LeafCertificates.relabel c661d4b856112264e PortBatch.g90 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem c51b4f0323ce1ddee : Universal (edge c2252428ccf65410d) 8 :=
  LeafCertificates.relabel c2252428ccf65410d PortPilot.g50 ([6, 0, 1, 7, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg50) (by decide)

theorem c0bb9fef86de12a01 : Universal (edge c93e0c78bc7ac8fbc) 5 :=
  LeafCertificates.relabel c93e0c78bc7ac8fbc PortBatch.g314 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem c702e2705e5e0a639 : Universal (edge cdbaec95cdebcc51f) 9 :=
  LeafCertificates.relabel cdbaec95cdebcc51f PortBatch.g374 ([6, 0, 7, 5, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem c026689d8cec821c2 : Universal (edge c8b07f19d6962ac0e) 7 :=
  LeafCertificates.relabel c8b07f19d6962ac0e PortPilot.g9 ([5, 6, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem c61f5e214561d07a1 : Universal (edge ce7958b67b4d8b11b) 4 :=
  LeafCertificates.relabel ce7958b67b4d8b11b PortBatch.g8 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem caddc81854c14e618 : Universal (edge c769e03fdce7bdb20) 8 :=
  LeafCertificates.relabel c769e03fdce7bdb20 PortBatch.g655 ([5, 4, 6, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem cab3845b0147c9242 : Universal (edge cff40d2ed260918f0) 7 :=
  LeafCertificates.relabel cff40d2ed260918f0 DeferredCases.g38 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem c271e96926238dbaa : Universal (edge ca8af8827d71dabdd) 12 :=
  LeafCertificates.relabel ca8af8827d71dabdd PendantCases.g162 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg162) (by decide)

theorem c138bc7013e2ca230 : Universal (edge c34b0b0aa52b7d55a) 10 :=
  LeafCertificates.relabel c34b0b0aa52b7d55a PureSites.g1194 ([1, 0, 8, 7, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1194) (by decide)

theorem c4358d3b68ba93fd5 : Universal (edge c0817f6b87b1c7344) 9 :=
  LeafCertificates.relabel c0817f6b87b1c7344 PortBatch.g335 ([8, 0, 2, 1, 4, 3, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg335) (by decide)

theorem c276d0969244e6a7e : Universal (edge c7d11c95d9044be65) 9 :=
  LeafCertificates.relabel c7d11c95d9044be65 PortBatch.g704 ([6, 5, 7, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg704) (by decide)

theorem ced8fa59e47687b35 : Universal (edge c16a1808a9673cda5) 15 :=
  LeafCertificates.relabel c16a1808a9673cda5 PendantCorners21.g29 ([1, 0, 2, 3, 4, 10, 11, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCorners21.boundg29) (by decide)

theorem c24dec78292ceb431 : Universal (edge c7af2a3024c59d00c) 9 :=
  LeafCertificates.relabel c7af2a3024c59d00c DeferredCases.g16 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem c68103f3101b5b7fa : Universal (edge ca425809251ef8f42) 13 :=
  LeafCertificates.relabel ca425809251ef8f42 PendantCases.g313 ([2, 1, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCases.boundg313) (by decide)

theorem cbe3a9f1ca7977706 : Universal (edge c26f900609ff7471c) 8 :=
  LeafCertificates.relabel c26f900609ff7471c PortBatch.g304 ([0, 5, 6, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg304) (by decide)

theorem cf97326b1a1177b5e : Universal (edge cce18eddf81fad333) 5 :=
  LeafCertificates.relabel cce18eddf81fad333 NearLeaf.g142 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem c30c98f5ba187b9f9 : Universal (edge cddd3315624e546a5) 11 :=
  LeafCertificates.relabel cddd3315624e546a5 ShortGaps.g370 ([5, 1, 6, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @ShortGaps.boundg370) (by decide)

theorem c3b0b80730c23dedc : Universal (edge cd2f2a93e55e66069) 7 :=
  LeafCertificates.relabel cd2f2a93e55e66069 DeferredCases.g37 ([5, 0, 2, 3, 4, 1]).get true (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

theorem c593b3c80f7d010a7 : Universal (edge c3ff6f20edbdc4c73) 10 :=
  LeafCertificates.relabel c3ff6f20edbdc4c73 PendantCases.g792 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg792) (by decide)

theorem c48fe9f87c80460c8 : Universal (edge c5bd8c58ef6b14a52) 4 :=
  LeafCertificates.relabel c5bd8c58ef6b14a52 PortBatch.g312 ([2, 0, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

theorem cc26c62a30a8a2811 : Universal (edge c66e404d1500c3a2c) 9 :=
  LeafCertificates.relabel c66e404d1500c3a2c PortBatch.g335 ([1, 4, 8, 3, 5, 6, 7, 0, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg335) (by decide)

theorem c04701d286e06a7d2 : Universal (edge c4a57b5628e21a0b3) 5 :=
  LeafCertificates.relabel c4a57b5628e21a0b3 PortPilot.g32 ([1, 3, 2, 0, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

theorem cbfaec163ec752f6f : Universal (edge c1379f94ec06b1dd4) 5 :=
  LeafCertificates.relabel c1379f94ec06b1dd4 PortPilot.g32 ([1, 3, 0, 4, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg32) (by decide)

theorem c5ea4c8295b32e3a0 : Universal (edge c51c5f0323bff812b) 9 :=
  LeafCertificates.relabel c51c5f0323bff812b PortBatch.g114 ([0, 1, 3, 4, 5, 6, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem c2e8bd8e7033ed314 : Universal (edge c66e819babe5e1973) 4 :=
  LeafCertificates.relabel c66e819babe5e1973 PortBatch.g312 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

theorem c68ac1a825e2fa465 : Universal (edge cb23d8d914d854495) 11 :=
  LeafCertificates.relabel cb23d8d914d854495 PureSites.g447 ([1, 0, 2, 4, 5, 6, 7, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg447) (by decide)

theorem cf476af3198773890 : Universal (edge c0451b5389992dc35) 4 :=
  LeafCertificates.relabel c0451b5389992dc35 PortBatch.g312 ([0, 2, 3, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

theorem c6e3fccb4979b6d37 : Universal (edge c7fc55cdbd335918e) 9 :=
  LeafCertificates.relabel c7fc55cdbd335918e ShortGaps.g488 ([2, 3, 7, 0, 4, 5, 6, 1]).get true (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem ce736c2b30c4ebdd2 : Universal (edge c5621412ea5c38f06) 9 :=
  LeafCertificates.relabel c5621412ea5c38f06 PortBatch.g379 ([4, 1, 5, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem cd1f5035c87aaadd2 : Universal (edge c4e570e8c52a4138b) 11 :=
  LeafCertificates.relabel c4e570e8c52a4138b PureSites.g632 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg632) (by decide)

theorem c42fa995d883ceecf : Universal (edge cb08df841ae3edc70) 5 :=
  LeafCertificates.relabel cb08df841ae3edc70 NearLeaf.g142 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem c20b439cc7e307dfa : Universal (edge cee678d5aebbaeeb2) 12 :=
  LeafCertificates.relabel cee678d5aebbaeeb2 PureSites.g803 ([4, 1, 3, 0, 2, 5, 7, 8, 9, 10, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg803) (by decide)

theorem ccb37082f05b89ac6 : Universal (edge c423c502da96e9417) 12 :=
  LeafCertificates.relabel c423c502da96e9417 PendantCases.g380 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg380) (by decide)

theorem cfcf0c1f472806b93 : Universal (edge c46af4f45c8099bfd) 9 :=
  LeafCertificates.relabel c46af4f45c8099bfd PortBatch.g351 ([2, 1, 0, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg351) (by decide)

theorem cd52394899e079b9d : Universal (edge c189f609d6119be9f) 10 :=
  LeafCertificates.relabel c189f609d6119be9f PortBatch.g159 ([3, 0, 1, 2, 4, 6, 7, 8, 9, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg159) (by decide)

theorem c790f116861bcda95 : Universal (edge c1ed2a58968c87da2) 7 :=
  LeafCertificates.relabel c1ed2a58968c87da2 PureSites.g763 ([2, 1, 0, 4, 6, 3, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg763) (by decide)

theorem c3f7b98ad6255b5b8 : Universal (edge c4bafa5ebe562f5d8) 13 :=
  LeafCertificates.relabel c4bafa5ebe562f5d8 PendantCorners61.g21 ([7, 6, 8, 9, 10, 0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @PendantCorners61.boundg21) (by decide)

def s3cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  max (s3coreCost t) (4-(r+2*t))

theorem c047311e354f3ecf3 : Universal (edge c84e6e3a448a9c13c) 10 :=
  LeafCertificates.relabel c84e6e3a448a9c13c PortBatch.g298 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem c87bcfee4b173c715 : Universal (edge c1fde76dc069582d6) 10 :=
  LeafCertificates.relabel c1fde76dc069582d6 PortBatch.g361 ([6, 0, 1, 7, 8, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

theorem ca3d9f946a804c088 : Universal (edge c36ef7c515de87f9a) 7 :=
  LeafCertificates.relabel c36ef7c515de87f9a PortBatch.g352 ([2, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

def s4cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  max (s4coreCost t) (2-(r+2*t))

theorem c353ffd9bbcddf76e : Universal (edge c251688b601cfb0ee) 10 :=
  LeafCertificates.relabel c251688b601cfb0ee NearLeaf.g21 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem c64f95068becb5602 : Universal (edge ca9a0385b9358d8f4) 10 :=
  LeafCertificates.relabel ca9a0385b9358d8f4 NearLeaf.g20 ([1, 0, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg20) (by decide)

def cb9ccfdb35aedf4af : Rooting (rev (edge c241b2d77a6336f31)) :=
  ⟨2,([1, 2, 2, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9]).get,([2, 1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c3c8e766692488dea : Rooting (rev (edge ccf2965b63d7142c0)) :=
  ⟨2,([1, 2, 2, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0]).get,([2, 1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem ceefeb630d5cca25e : Universal (edge c63ef0cd8e0bff997) 6 :=
  LeafCertificates.relabel c63ef0cd8e0bff997 PortBatch.g306 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem c4ca3967b0380e087 : Universal (edge cf8c91edd16cdbc1d) 8 :=
  LeafCertificates.relabel cf8c91edd16cdbc1d PureSites.g1855 ([1, 0, 5, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg1855) (by decide)

theorem ce561aaf504b5cf8e : Universal (edge ca50e0380f1a636aa) 10 :=
  LeafCertificates.relabel ca50e0380f1a636aa PendantCases.g792 ([6, 0, 1, 5, 2, 3, 4]).get true (by decide) (by decide) (by exact @PendantCases.boundg792) (by decide)

theorem c1c5bf45b16136865 : Universal (edge c619b849d39f7c866) 6 :=
  LeafCertificates.relabel c619b849d39f7c866 DeferredCases.g5 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

theorem cc6c97be72834fc16 : Universal (edge ca4500f1637931857) 9 :=
  LeafCertificates.relabel ca4500f1637931857 PilotChildren.g66 ([6, 0, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg66) (by decide)

theorem c0ed563e7e066eb3d : Universal (edge cfcd34bf086bdd5d5) 8 :=
  LeafCertificates.relabel cfcd34bf086bdd5d5 PortBatch.g391 ([2, 1, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem cdd91e32f959088bd : Universal (edge ca8187bd67f96cef0) 4 :=
  LeafCertificates.relabel ca8187bd67f96cef0 DeferredCases.g56 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem c8f4805021ac56b61 : Universal (edge cbc7cb2508d9826a5) 7 :=
  LeafCertificates.relabel cbc7cb2508d9826a5 PilotChildren.g70 ([2, 1, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg70) (by decide)

theorem cf3bab5e57a4620f2 : Universal (edge c6c7f05bb7522a97d) 9 :=
  LeafCertificates.relabel c6c7f05bb7522a97d PendantCases.g169 ([4, 3, 5, 6, 7, 0, 1, 2]).get true (by decide) (by decide) (by exact @PendantCases.boundg169) (by decide)

theorem c8284aa92710aa318 : Universal (edge c08f910c6c5d14686) 8 :=
  LeafCertificates.relabel c08f910c6c5d14686 NearLeaf.g16 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem c5befdd6546b6af78 : Universal (edge c2bb3226db03bf6de) 8 :=
  LeafCertificates.relabel c2bb3226db03bf6de PortBatch.g437 ([2, 1, 0, 3, 6, 7, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg437) (by decide)

theorem ce358ee37b2f99da7 : Universal (edge ceb6d35e1c6da1e47) 8 :=
  LeafCertificates.relabel ceb6d35e1c6da1e47 PureSites.g184 ([3, 4, 0, 2, 1, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg184) (by decide)

theorem c783b0f18c309ad36 : Universal (edge c2454bc19a746721f) 12 :=
  LeafCertificates.relabel c2454bc19a746721f PendantCorners07.g5 ([0, 7, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCorners07.boundg5) (by decide)

def s5cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s5coreCost t) (3-(r+2*t))

theorem ce33bc70a95f8b043 : Universal (edge cb45842e451344a30) 6 :=
  LeafCertificates.relabel cb45842e451344a30 PortBatch.g245 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem c71dd04f704182b33 : Universal (edge c9fb9ebe03fe37527) 12 :=
  LeafCertificates.relabel c9fb9ebe03fe37527 PendantCases.g679 ([7, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg679) (by decide)

def c5f99b4361cc5ef3f : Rooting (edge c4c4a4d110704fb74) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c40a2cf64b1ee3e84 : Rooting (edge ce0eec3844226d931) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1]).get,rfl,by decide,by decide,by decide⟩

def c789d8e5ed2e60123 : Rooting (edge c35c9e9fb720e36a1) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cdc4bc573883296a0 : Rooting (edge c0a2ff3f05c6b409b) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c55d6e59ba98bcae5 : Rooting (edge cfb12be8e72979c11) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def cf0055b1aa64179a1 : Rooting (edge cec2aea0380affb3a) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def c0e84a48e8cbb8637 : Rooting (edge cf4b68697c50a2a10) :=
  ⟨0,([0, 0, 1, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0, 0, 0, 0, 0, 0]).get,([0, 1, 2, 3, 4, 4, 4, 4, 4, 2, 3, 3, 3, 1, 1, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem c4ce36e91b7f556f8 : Universal (edge c34c48e5c53b21761) 11 :=
  LeafCertificates.relabel c34c48e5c53b21761 LeafTrials.g25 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem cbe30d954cb02669a : Universal (edge c60dfb03afe6070d1) 4 :=
  LeafCertificates.relabel c60dfb03afe6070d1 PortPilot.g12 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem c3e68127731f5993d : Universal (edge ce1e0222b86322142) 14 :=
  LeafCertificates.relabel ce1e0222b86322142 PortBatch.g888 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PortBatch.boundg888) (by decide)

theorem c523b4ba74c84dc2d : Universal (edge cf3828014f4936468) 12 :=
  LeafCertificates.relabel cf3828014f4936468 PortBatch.g878 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

theorem c12c7081d01176b5b : Universal (edge ce8b8f243e7738b8b) 10 :=
  LeafCertificates.relabel ce8b8f243e7738b8b PortBatch.g865 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg865) (by decide)

theorem ca9dd0f6903a9b005 : Universal (edge cf1f99497ee7ca63e) 5 :=
  LeafCertificates.relabel cf1f99497ee7ca63e PortBatch.g358 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem c8fa395291158c4a5 : Universal (edge ce6be4d07246a9e22) 10 :=
  LeafCertificates.relabel ce6be4d07246a9e22 ShortGaps.g361 ([8, 6, 5, 7, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @ShortGaps.boundg361) (by decide)

theorem c08c16c48291e1209 : Universal (edge c139c905d6b4e4a53) 8 :=
  LeafCertificates.relabel c139c905d6b4e4a53 PortBatch.g300 ([7, 0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg300) (by decide)

theorem c60586e8e0acb467a : Universal (edge cd08adc3731cba15e) 7 :=
  LeafCertificates.relabel cd08adc3731cba15e PortPilot.g9 ([5, 6, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

theorem c573916a96abaf2f6 : Universal (edge ce09b700fa10a4305) 4 :=
  LeafCertificates.relabel ce09b700fa10a4305 PortPilot.g29 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem c0b9f34a2f0e45f5f : Universal (edge ce184b2d5dc92059c) 3 :=
  LeafCertificates.relabel ce184b2d5dc92059c NearLeaf.g28 ([2, 0, 1]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

theorem c76806c73759d4979 : Universal (edge c27f045482b4c24b2) 9 :=
  LeafCertificates.relabel c27f045482b4c24b2 DeferredCases.g16 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg16) (by decide)

theorem c62d55f7d0b79f896 : Universal (edge cb777434cc9aaa5e8) 13 :=
  LeafCertificates.relabel cb777434cc9aaa5e8 PendantCases.g152 ([7, 3, 4, 5, 6, 0, 1, 2, 8, 9, 10]).get false (by decide) (by decide) (by exact @PendantCases.boundg152) (by decide)

theorem cd80a0f7b884c2258 : Universal (edge ca876a0e2ab533926) 11 :=
  LeafCertificates.relabel ca876a0e2ab533926 PendantCases.g592 ([1, 2, 5, 6, 0, 3, 4, 7, 8, 9]).get false (by decide) (by decide) (by exact @PendantCases.boundg592) (by decide)

theorem cf3e5c86766ea86aa : Universal (edge c215b9eeb86b4f405) 10 :=
  LeafCertificates.relabel c215b9eeb86b4f405 PendantCorners59.g54 ([7, 6, 8, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners59.boundg54) (by decide)

theorem c466b49a295a2bc5b : Universal (edge c4f913935edc9cd1d) 6 :=
  LeafCertificates.relabel c4f913935edc9cd1d PortBatch.g245 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem cebb2447e0d985586 : Universal (edge c2b05a65f8ff651aa) 6 :=
  LeafCertificates.relabel c2b05a65f8ff651aa PilotChildren.g738 ([2, 1, 0, 4, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg738) (by decide)

theorem cdba02a2d3fcc6a33 : Universal (edge cc531506281b4af44) 8 :=
  LeafCertificates.relabel cc531506281b4af44 PilotChildren.g773 ([5, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

theorem c4b155e78f6196097 : Universal (edge c86bb33dab8baff29) 12 :=
  LeafCertificates.relabel c86bb33dab8baff29 PendantCases.g401 ([9, 5, 6, 7, 8, 0, 2, 3, 4, 1]).get false (by decide) (by decide) (by exact @PendantCases.boundg401) (by decide)

theorem c93df4c9e5a025ed9 : Universal (edge cf34391213d6840c6) 10 :=
  LeafCertificates.relabel cf34391213d6840c6 PortBatch.g361 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

theorem c2870cd3f581f41ac : Universal (edge c8161519fb1a4dc47) 8 :=
  LeafCertificates.relabel c8161519fb1a4dc47 PortPilot.g50 ([1, 0, 7, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg50) (by decide)

theorem c1392da4d42cb48ec : Universal (edge cca39cb3def80db1c) 14 :=
  LeafCertificates.relabel cca39cb3def80db1c PendantCorners21.g19 ([1, 5, 6, 7, 8, 9, 0, 3, 4, 10, 2]).get true (by decide) (by decide) (by exact @PendantCorners21.boundg19) (by decide)

theorem c1463c3f58544d1c3 : Universal (edge c765d14f5f324bcfd) 15 :=
  LeafCertificates.relabel c765d14f5f324bcfd PendantCorners21.g29 ([1, 5, 6, 7, 8, 9, 0, 3, 4, 10, 2, 11]).get true (by decide) (by decide) (by exact @PendantCorners21.boundg29) (by decide)

def s6cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  max (s6coreCost t) (4-(r+2*t))

def s7cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  max (s7coreCost t) (3-(r+2*t))

def c368fe464614507b7 : Rooting (rev (edge cc776aedf8fb66b88)) :=
  ⟨2,([1, 2, 2, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9]).get,([2, 1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def cfc9d26f3d7d29463 : Rooting (rev (edge c61cbc5efe7748c63)) :=
  ⟨2,([1, 2, 2, 2, 3, 3, 3, 3, 3, 1, 9, 9, 9, 0]).get,([2, 1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem cae12e36ce15d499c : Universal (edge cb8d16447b723eac7) 4 :=
  LeafCertificates.relabel cb8d16447b723eac7 PortBatch.g8 ([1, 2, 0, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem c580156023af2ad70 : Universal (edge c51c45282374beb27) 3 :=
  LeafCertificates.relabel c51c45282374beb27 DeferredCases.g82 ([1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

theorem c292a4169010ea257 : Universal (edge c78b4206075b260d9) 5 :=
  LeafCertificates.relabel c78b4206075b260d9 PortBatch.g314 ([0, 3, 1, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem c4e2d5798643819f9 : Universal (edge c2c774f5b319b9aa1) 4 :=
  LeafCertificates.relabel c2c774f5b319b9aa1 DeferredCases.g49 ([1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def c719f73c673e4fc92 : Rooting (rev (edge c524360e8adbea85e)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 12, 12, 12]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c060f4f0d82fc544d : Rooting (rev (edge c925f694523907915)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 2, 2, 0, 8, 8, 8, 0, 12, 12, 12, 12, 12]).get,([1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem cbc9e560ed3051062 : Universal (edge c96c41e37559dd2b6) 13 :=
  LeafCertificates.relabel c96c41e37559dd2b6 PendantCases.g663 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg663) (by decide)

theorem ca6fc69eb2a5240a9 : Universal (edge cae44a7f27cdab4cf) 8 :=
  LeafCertificates.relabel cae44a7f27cdab4cf DeferredCases.g20 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

def s8cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 1 else
  if r=2 ∧ t=0 then 1 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s8coreCost t) (5-(r+2*t))

theorem c8796e3ddb13f0acb : Universal (edge c4651e3709bb3fe98) 10 :=
  LeafCertificates.relabel c4651e3709bb3fe98 NearLeaf.g11 ([1, 0, 2, 3, 5, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem c4bd374e89952bf46 : Universal (edge c589135ff8ef2b045) 22 :=
  LeafCertificates.relabel c589135ff8ef2b045 PureSites.g2207 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg2207) (by decide)

theorem ce1804c1bf8fb7a48 : Universal (edge ca966c5092c698991) 4 :=
  LeafCertificates.relabel ca966c5092c698991 DeferredCases.g56 ([0, 2, 1, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem c02414b844a09d3ac : Universal (edge c17703e7aad2c957b) 8 :=
  LeafCertificates.relabel c17703e7aad2c957b PureSites.g146 ([0, 6, 2, 1, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg146) (by decide)

theorem cf963b79ffd77d7be : Universal (edge cf623f9a0f1e533e0) 9 :=
  LeafCertificates.relabel cf623f9a0f1e533e0 PureSites.g149 ([1, 7, 3, 2, 4, 5, 6, 8, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg149) (by decide)

theorem c7d837ab78259280f : Universal (edge c5ec801b62eaa2014) 8 :=
  LeafCertificates.relabel c5ec801b62eaa2014 PortBatch.g652 ([5, 1, 0, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem c75568acade2a4d89 : Universal (edge cb49d132a9931a46f) 8 :=
  LeafCertificates.relabel cb49d132a9931a46f PortBatch.g655 ([5, 0, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem c39e3a72c41d0dabe : Universal (edge c0380afbdfa76d05b) 9 :=
  LeafCertificates.relabel c0380afbdfa76d05b PilotChildren.g1037 ([0, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg1037) (by decide)

def s9cost (r t : ℕ) : ℕ :=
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
  max (s9coreCost t) (7-(r+2*t))

theorem cc24335743d01cc5a : Universal (edge c78f0d1ed3a1fbb59) 8 :=
  LeafCertificates.relabel c78f0d1ed3a1fbb59 PureSites.g100 ([0, 6, 2, 1, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg100) (by decide)

theorem c2e140338816efce3 : Universal (edge c65214964dfdb7687) 9 :=
  LeafCertificates.relabel c65214964dfdb7687 PureSites.g106 ([1, 7, 3, 2, 4, 5, 6, 8, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg106) (by decide)

theorem cf534aa52aab50423 : Universal (edge cd0288fc409a5796f) 14 :=
  LeafCertificates.relabel cd0288fc409a5796f PendantCorners08.g58 ([5, 0, 1, 11, 12, 7, 8, 9, 10, 4, 6, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg58) (by decide)

def s10cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s10coreCost t) (5-(r+2*t))

def s11cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s11coreCost t) (5-(r+2*t))

theorem c50b7112508afef0b : Universal (edge c5f5b94c6e2d557f1) 14 :=
  LeafCertificates.relabel c5f5b94c6e2d557f1 PendantCorners08.g53 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg53) (by decide)

def c0ee6fc0c6312827e : Rooting (rev (edge cc56f8ef0b1c529f5)) :=
  ⟨2,([2, 2, 2, 2, 3, 3, 3, 2, 7, 7, 7, 1, 11]).get,([1, 1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩

def cdab99a13a184fe6a : Rooting (rev (edge caaf55ca079350d21)) :=
  ⟨2,([2, 2, 2, 2, 3, 3, 3, 2, 7, 7, 7, 1, 11, 0]).get,([1, 1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 2, 3, 2]).get,rfl,by decide,by decide,by decide⟩

def c8267cedf79cf87ad : Rooting (rev (edge c9bf4c81222ac0f5a)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 1, 6, 6, 6, 1, 10, 10, 10, 0, 14]).get,([1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c0e1b88f2793975ff : Universal (edge c4bf2f3ef40ac2607) 16 :=
  LeafCertificates.relabel c4bf2f3ef40ac2607 PendantCases.g90 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9]).get false (by decide) (by decide) (by exact @PendantCases.boundg90) (by decide)

theorem c75ecb84c8f71f6c3 : Universal (edge c920c1ae73cb5d2dc) 10 :=
  LeafCertificates.relabel c920c1ae73cb5d2dc NearLeaf.g11 ([1, 0, 2, 3, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @NearLeaf.boundg11) (by decide)

theorem ccd7b8f2d858ca805 : Universal (edge c8a75f6f167b7ab45) 11 :=
  LeafCertificates.relabel c8a75f6f167b7ab45 PortBatch.g775 ([0, 5, 6, 7, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem cef15c49437f331d7 : Universal (edge c3dcd9d8a3997b537) 9 :=
  LeafCertificates.relabel c3dcd9d8a3997b537 PortBatch.g287 ([1, 0, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem c9410e44c447ca132 : Universal (edge c9a676aa73f923719) 7 :=
  LeafCertificates.relabel c9a676aa73f923719 PortBatch.g254 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg254) (by decide)

theorem c2927fd5cdbae10c0 : Universal (edge c32d1fb847da86d6d) 11 :=
  LeafCertificates.relabel c32d1fb847da86d6d PendantCorners09.g48 ([0, 3, 4, 5, 6, 1, 2, 7]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg48) (by decide)

theorem cfc8adcdb4dbde551 : Universal (edge cb2403b8154ec4618) 13 :=
  LeafCertificates.relabel cb2403b8154ec4618 PortBatch.g890 ([1, 2, 3, 4, 5, 0, 7, 8, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

theorem cd861718e78dd3fa6 : Universal (edge c3f6352820471d48b) 5 :=
  LeafCertificates.relabel c3f6352820471d48b NearLeaf.g142 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem c6f96d1fcf7cc0a7b : Universal (edge c8b9caf0444d8782c) 10 :=
  LeafCertificates.relabel c8b9caf0444d8782c PortBatch.g867 ([1, 0, 5, 6, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg867) (by decide)

theorem c21583b3dcab2de08 : Universal (edge c2edfeda8be4a855d) 13 :=
  LeafCertificates.relabel c2edfeda8be4a855d PortBatch.g458 ([1, 2, 4, 5, 6, 0, 7, 8, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg458) (by decide)

theorem c8973c2a66539cf77 : Universal (edge c90973f2a55248060) 11 :=
  LeafCertificates.relabel c90973f2a55248060 PureSites.g632 ([1, 2, 4, 5, 6, 0, 7, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg632) (by decide)

theorem cd0ada93ae29a63b3 : Universal (edge c25ceaa8fb88a1662) 12 :=
  LeafCertificates.relabel c25ceaa8fb88a1662 PortBatch.g371 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg371) (by decide)

theorem c8fd761d728921ebc : Universal (edge c16c79a23bb67a484) 11 :=
  LeafCertificates.relabel c16c79a23bb67a484 ShortGaps.g370 ([5, 1, 0, 2, 3, 6, 4]).get false (by decide) (by decide) (by exact @ShortGaps.boundg370) (by decide)

theorem cc1895bc35dc55235 : Universal (edge c1e9a23e9944f1979) 13 :=
  LeafCertificates.relabel c1e9a23e9944f1979 PendantCases.g761 ([0, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem c214734bfa773a838 : Universal (edge c12674a1aca7e2807) 5 :=
  LeafCertificates.relabel c12674a1aca7e2807 NearLeaf.g106 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @NearLeaf.boundg106) (by decide)

theorem c15cc085b83a9ad78 : Universal (edge c18b1a77fe1e9baad) 14 :=
  LeafCertificates.relabel c18b1a77fe1e9baad PendantCorners08.g52 ([0, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg52) (by decide)

theorem c514cbd63d2749ca9 : Universal (edge c7cde806b27370839) 21 :=
  LeafCertificates.relabel c7cde806b27370839 PendantCorners08.g57 ([0, 1, 2, 12, 13, 5, 6, 7, 8, 9, 10, 11, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg57) (by decide)

def s12cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s12coreCost t) (5-(r+2*t))

def s13cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s13coreCost t) (5-(r+2*t))

def s14cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s14coreCost t) (5-(r+2*t))

theorem c9b4cb4166ffea7ec : Universal (edge c5bb7a1ac48fa0d81) 8 :=
  LeafCertificates.relabel c5bb7a1ac48fa0d81 PortBatch.g655 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem c2517a0107f3f2b6b : Universal (edge c1c673f7df4c6e187) 4 :=
  LeafCertificates.relabel c1c673f7df4c6e187 DeferredCases.g56 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem c298219fddce255d8 : Universal (edge c4288286971b258ac) 8 :=
  LeafCertificates.relabel c4288286971b258ac PureSites.g100 ([0, 6, 2, 1, 3, 4, 5, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg100) (by decide)

theorem c146dc940865ff111 : Universal (edge c9466b802b6cec4b8) 9 :=
  LeafCertificates.relabel c9466b802b6cec4b8 PureSites.g106 ([0, 7, 3, 2, 4, 5, 6, 8, 1]).get true (by decide) (by decide) (by exact @PureSites.boundg106) (by decide)

theorem cc2a21378218c56a6 : Universal (edge c598d9f384a19b30b) 8 :=
  LeafCertificates.relabel c598d9f384a19b30b PortBatch.g652 ([5, 1, 0, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem c3ee922a66053eb1d : Universal (edge cb47ac83b6a4119e2) 9 :=
  LeafCertificates.relabel cb47ac83b6a4119e2 PortBatch.g320 ([6, 1, 2, 3, 4, 0, 7, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

def s15cost (r t : ℕ) : ℕ :=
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
  max (s15coreCost t) (7-(r+2*t))

theorem c74ef45de155a059a : Universal (edge c3664f634924a8ce2) 6 :=
  LeafCertificates.relabel c3664f634924a8ce2 PilotChildren.g793 ([2, 1, 0, 4, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg793) (by decide)

theorem cb3cd95fc16a18f86 : Universal (edge ce44a9215c2b05301) 10 :=
  LeafCertificates.relabel ce44a9215c2b05301 PureSites.g2551 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2551) (by decide)

def s16cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s16coreCost t) (5-(r+2*t))

def s17cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s17coreCost t) (5-(r+2*t))

theorem c95041e7cf40f304b : Universal (edge ce694b353eee15917) 8 :=
  LeafCertificates.relabel ce694b353eee15917 PortBatch.g652 ([0, 4, 5, 6, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem c62908b21e3a45972 : Universal (edge cfb65226eb0e7151b) 22 :=
  LeafCertificates.relabel cfb65226eb0e7151b PureSites.g2053 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @PureSites.boundg2053) (by decide)

def s18cost (r t : ℕ) : ℕ :=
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
  max (s18coreCost t) (7-(r+2*t))

theorem c3bd2ac33e19fe270 : Universal (edge c4c145195bcb2a1f4) 7 :=
  LeafCertificates.relabel c4c145195bcb2a1f4 PortBatch.g319 ([1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg319) (by decide)

theorem ce43af925b9eda8ad : Universal (edge cfbcd619aa2038195) 8 :=
  LeafCertificates.relabel cfbcd619aa2038195 PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem c1c1ff65b5013cb1a : Universal (edge c9196becda0bf7b74) 8 :=
  LeafCertificates.relabel c9196becda0bf7b74 PortBatch.g655 ([1, 4, 5, 6, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem c5daa1628faa96bdc : Universal (edge c7fe05593247a6177) 14 :=
  LeafCertificates.relabel c7fe05593247a6177 PendantCorners08.g58 ([8, 0, 1, 11, 12, 4, 5, 6, 7, 9, 10, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg58) (by decide)

def s19cost (r t : ℕ) : ℕ :=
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
  max (s19coreCost t) (6-(r+2*t))

theorem cb1f696989f800c47 : Universal (edge c590f4a9baa278ac7) 7 :=
  LeafCertificates.relabel c590f4a9baa278ac7 DeferredCases.g41 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg41) (by decide)

theorem c442d32321fa3db9a : Universal (edge c9c93459f2079f75a) 8 :=
  LeafCertificates.relabel c9c93459f2079f75a PortBatch.g652 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem c349682b24560db15 : Universal (edge cc23db31b4336bb77) 8 :=
  LeafCertificates.relabel cc23db31b4336bb77 PureSites.g146 ([0, 2, 1, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg146) (by decide)

theorem c6fa1e9afee35810e : Universal (edge c8df1ff4008a2c650) 16 :=
  LeafCertificates.relabel c8df1ff4008a2c650 PendantCorners08.g48 ([0, 7, 8, 9, 10, 3, 4, 5, 6, 1, 2, 11]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg48) (by decide)

theorem cc45d6ff5b1437cc5 : Universal (edge c6251ff09dec8e1ec) 12 :=
  LeafCertificates.relabel c6251ff09dec8e1ec PendantCases.g602 ([0, 2, 3, 6, 1, 4, 5, 7, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg602) (by decide)

def s20cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s20coreCost t) (5-(r+2*t))

def s21cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s21coreCost t) (5-(r+2*t))

theorem cd9a257c447c0be80 : Universal (edge c8436cd5ab7e67588) 11 :=
  LeafCertificates.relabel c8436cd5ab7e67588 PortBatch.g775 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem c89171ff0c18b8f90 : Universal (edge cd456656f8dc8b4a7) 12 :=
  LeafCertificates.relabel cd456656f8dc8b4a7 PureSites.g983 ([4, 5, 6, 7, 8, 0, 9, 10, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg983) (by decide)

def c038ece2a91537c85 : Rooting (rev (edge ca4708e71b5894c03)) :=
  ⟨2,([2, 2, 2, 2, 3, 3, 3, 2, 7, 7, 1, 10, 10]).get,([1, 1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

def c220590c608f33974 : Rooting (rev (edge c4a4b2c061b8f4f8a)) :=
  ⟨2,([2, 2, 2, 2, 3, 3, 3, 2, 7, 7, 1, 10, 10, 0]).get,([1, 1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 3, 3, 2]).get,rfl,by decide,by decide,by decide⟩

def c1908b4cae9121175 : Rooting (rev (edge c3bc113bda2ecbdfb)) :=
  ⟨1,([1, 1, 1, 2, 2, 2, 1, 6, 6, 6, 1, 10, 10, 0, 13, 13]).get,([1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 3, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c83e4922c886860f1 : Universal (edge cee8895feae93952d) 9 :=
  LeafCertificates.relabel cee8895feae93952d PortBatch.g287 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg287) (by decide)

theorem c530a9deb52db3927 : Universal (edge c16af6cb373df6c9c) 6 :=
  LeafCertificates.relabel c16af6cb373df6c9c NearLeaf.g44 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem c0be589a98ff180e4 : Universal (edge c703d2ef855a6461f) 14 :=
  LeafCertificates.relabel c703d2ef855a6461f PendantCorners08.g58 ([0, 1, 11, 12, 7, 8, 9, 10, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg58) (by decide)

def s22cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s22coreCost t) (5-(r+2*t))

def s23cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 1 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s23coreCost t) (5-(r+2*t))

theorem caa851183533f2767 : Universal (edge c2ab10863021ede9e) 8 :=
  LeafCertificates.relabel c2ab10863021ede9e PortBatch.g655 ([1, 4, 5, 6, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem cf9fb3f5633b99fac : Universal (edge c039875d8305e851a) 8 :=
  LeafCertificates.relabel c039875d8305e851a PortBatch.g655 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

def s24cost (r t : ℕ) : ℕ :=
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
  max (s24coreCost t) (7-(r+2*t))

theorem c9e90ac2fa125df5c : Universal (edge c422d08ea43d2d650) 7 :=
  LeafCertificates.relabel c422d08ea43d2d650 PureSites.g2328 ([1, 0, 4, 5, 6, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg2328) (by decide)

theorem c0d7153a4b0805777 : Universal (edge c2692899aa7e4fab6) 8 :=
  LeafCertificates.relabel c2692899aa7e4fab6 PortBatch.g652 ([0, 4, 5, 6, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

def s25cost (r t : ℕ) : ℕ :=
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
  max (s25coreCost t) (6-(r+2*t))

theorem c4834e8bfc855a6d2 : Universal (edge c7dcea943d1a44ce4) 8 :=
  LeafCertificates.relabel c7dcea943d1a44ce4 PortBatch.g765 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg765) (by decide)

theorem c072bea65a6b46345 : Universal (edge cf11fd80c11d4b45a) 10 :=
  LeafCertificates.relabel cf11fd80c11d4b45a PureSites.g1989 ([0, 5, 4, 6, 7, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1989) (by decide)

theorem cdcc3b1dbe086faa5 : Universal (edge cb0d132f76ada3f35) 7 :=
  LeafCertificates.relabel cb0d132f76ada3f35 PortPilot.g64 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem c7ae65c9020222273 : Universal (edge cd3ad4626794cfc9c) 14 :=
  LeafCertificates.relabel cd3ad4626794cfc9c PendantCases.g46 ([9, 0, 4, 5, 6, 7, 1, 2, 3, 8]).get true (by decide) (by decide) (by exact @PendantCases.boundg46) (by decide)

theorem c8cd20e32bd290da7 : Universal (edge ca4aa61a30b4f6492) 14 :=
  LeafCertificates.relabel ca4aa61a30b4f6492 PendantCases.g674 ([8, 0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg674) (by decide)

theorem c9004a5349cb87ba0 : Universal (edge c58c11e0b500981fb) 8 :=
  LeafCertificates.relabel c58c11e0b500981fb PortBatch.g391 ([1, 2, 3, 0, 5, 6, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg391) (by decide)

theorem c6b6582bb8a2b2458 : Universal (edge c73a906e477b7c259) 9 :=
  LeafCertificates.relabel c73a906e477b7c259 PortBatch.g374 ([0, 6, 7, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg374) (by decide)

theorem ccacf6d7ae3b9876a : Universal (edge c80fa4cf0cf6edc48) 7 :=
  LeafCertificates.relabel c80fa4cf0cf6edc48 PortBatch.g352 ([2, 1, 0, 4, 5, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

theorem c118a834c00b865ec : Universal (edge c616ce74b50688be9) 12 :=
  LeafCertificates.relabel c616ce74b50688be9 PortBatch.g449 ([1, 0, 9, 10, 2, 3, 4, 5, 7, 8, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg449) (by decide)

theorem cb728de7c6dd3bc3f : Universal (edge c0b3ade511881797e) 11 :=
  LeafCertificates.relabel c0b3ade511881797e PortBatch.g444 ([2, 0, 6, 7, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg444) (by decide)

theorem cf8f41e161e93919a : Universal (edge c9a03f61ec1cc9049) 7 :=
  LeafCertificates.relabel c9a03f61ec1cc9049 PilotChildren.g70 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg70) (by decide)

theorem c950063935ea380d6 : Universal (edge cc2fedb6d404794be) 6 :=
  LeafCertificates.relabel cc2fedb6d404794be NearLeaf.g44 ([2, 0, 5, 1, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem cf0608bfb42afa10c : Universal (edge c357f79414889e852) 9 :=
  LeafCertificates.relabel c357f79414889e852 PortBatch.g525 ([8, 3, 2, 5, 6, 0, 1, 4, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg525) (by decide)

theorem c2f91c2b3156d2f73 : Universal (edge ce8b963c1915a72a9) 5 :=
  LeafCertificates.relabel ce8b963c1915a72a9 PortBatch.g518 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

theorem cf4549b082c31c862 : Universal (edge cc04ad04c1f7bbc24) 6 :=
  LeafCertificates.relabel cc04ad04c1f7bbc24 ShortGaps.g184 ([3, 1, 0, 4, 5, 2]).get false (by decide) (by decide) (by exact @ShortGaps.boundg184) (by decide)

theorem c746a46b056f6bb43 : Universal (edge c7588fad7f178b726) 14 :=
  LeafCertificates.relabel c7588fad7f178b726 PendantCases.g773 ([8, 0, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg773) (by decide)

theorem c86bb281a07ad575a : Universal (edge c6c3316ce2b838189) 7 :=
  LeafCertificates.relabel c6c3316ce2b838189 PortBatch.g90 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem c0e834b2cc3183713 : Universal (edge c20fc357fe67f490b) 5 :=
  LeafCertificates.relabel c20fc357fe67f490b NearLeaf.g142 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem cefdd6906f25b5406 : Universal (edge c60f704b5d437bfdb) 8 :=
  LeafCertificates.relabel c60f704b5d437bfdb PilotChildren.g1040 ([1, 4, 5, 0, 6, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg1040) (by decide)

theorem c34aafbf8d59ac7a3 : Universal (edge cc70c8f6c7a89cbd4) 7 :=
  LeafCertificates.relabel cc70c8f6c7a89cbd4 DeferredCases.g52 ([0, 1, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg52) (by decide)

def s26cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s26coreCost t) (5-(r+2*t))

def s27cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s27coreCost t) (5-(r+2*t))

theorem c44c8006c33257488 : Universal (edge c5cd67f48ab915b81) 12 :=
  LeafCertificates.relabel c5cd67f48ab915b81 DeferredCases.g1 ([7, 4, 6, 8, 9, 10, 0, 1, 2, 3, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg1) (by decide)

theorem c2179a2a6d19f64b2 : Universal (edge c047e6f038eb6aad5) 10 :=
  LeafCertificates.relabel c047e6f038eb6aad5 PendantCases.g647 ([6, 7, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg647) (by decide)

theorem c7d2677b98c40522e : Universal (edge cef3d0531cd5e5074) 12 :=
  LeafCertificates.relabel cef3d0531cd5e5074 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem c49522fa03184e468 : Universal (edge cab42cd3792d44b17) 6 :=
  LeafCertificates.relabel cab42cd3792d44b17 NearLeaf.g44 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem c5dda5eba85b8d802 : Universal (edge c990ca3abefcbc75c) 13 :=
  LeafCertificates.relabel c990ca3abefcbc75c PureSites.g1278 ([0, 8, 7, 9, 10, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1278) (by decide)

theorem c53a20569d2f022da : Universal (edge c346205c5638df694) 8 :=
  LeafCertificates.relabel c346205c5638df694 PilotChildren.g773 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg773) (by decide)

theorem c7997240998929960 : Universal (edge cedc0529d61254e78) 6 :=
  LeafCertificates.relabel cedc0529d61254e78 DeferredCases.g5 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

theorem c9a3e35fd995b5842 : Universal (edge c6cfb5d936be5b403) 14 :=
  LeafCertificates.relabel c6cfb5d936be5b403 PendantCorners08.g53 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PendantCorners08.boundg53) (by decide)

theorem c1e32f157f15fdd84 : Universal (edge c5c63ba1eb2de8da5) 10 :=
  LeafCertificates.relabel c5c63ba1eb2de8da5 NearLeaf.g21 ([1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem c62386c8c3c783c53 : Universal (edge c433ff8a55ed93c12) 16 :=
  LeafCertificates.relabel c433ff8a55ed93c12 PendantCases.g90 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg90) (by decide)

theorem ca3d6560dfc3017c2 : Universal (edge cc1e2d10e56b2b395) 7 :=
  LeafCertificates.relabel cc1e2d10e56b2b395 DeferredCases.g38 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @DeferredCases.boundg38) (by decide)

theorem c15a1f88f01a04e65 : Universal (edge c2ce652a708a92171) 5 :=
  LeafCertificates.relabel c2ce652a708a92171 NearLeaf.g142 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem ceb311bbe4db571c9 : Universal (edge cd44f966a45cc99ab) 12 :=
  LeafCertificates.relabel cd44f966a45cc99ab PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem c84425effa82211d9 : Universal (edge cf675fd5d727e7eac) 13 :=
  LeafCertificates.relabel cf675fd5d727e7eac PendantCases.g663 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PendantCases.boundg663) (by decide)

theorem c8da6132edc5bd317 : Universal (edge c36b3741798c54f4c) 13 :=
  LeafCertificates.relabel c36b3741798c54f4c PureSites.g1278 ([0, 8, 7, 9, 10, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1278) (by decide)

theorem c11f327c7ab03b913 : Universal (edge cf5b060387b8abfe8) 7 :=
  LeafCertificates.relabel cf5b060387b8abfe8 DeferredCases.g37 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @DeferredCases.boundg37) (by decide)

theorem c57f955a9a1a3c529 : Universal (edge ca75e1665b73ff26a) 11 :=
  LeafCertificates.relabel ca75e1665b73ff26a LeafTrials.g25 ([0, 1, 2, 3, 6, 4, 5]).get false (by decide) (by decide) (by exact @LeafTrials.boundg25) (by decide)

theorem ca138592ab17ef43e : Universal (edge c264b796e93e2a9b9) 13 :=
  LeafCertificates.relabel c264b796e93e2a9b9 PendantCases.g761 ([0, 1, 2, 3, 4, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg761) (by decide)

theorem cc0ac9e29f03ff766 : Universal (edge c5f1db9820fb76545) 9 :=
  LeafCertificates.relabel c5f1db9820fb76545 PortBatch.g379 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c0c4524a8c7e23edf : Universal (edge cc511fa904283d54c) 18 :=
  LeafCertificates.relabel cc511fa904283d54c PendantCorners08.g88 ([0, 1, 2, 9, 10, 5, 6, 7, 8, 3, 4]).get true (by decide) (by decide) (by exact @PendantCorners08.boundg88) (by decide)

def s28cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s28coreCost t) (5-(r+2*t))

def s29cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s29coreCost t) (5-(r+2*t))

theorem c32a096cfe7a315f3 : Universal (edge c5ddd5c13f98b8f81) 10 :=
  LeafCertificates.relabel c5ddd5c13f98b8f81 NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem c73191d4ac1956226 : Universal (edge c9d3f2404eafbdf6e) 10 :=
  LeafCertificates.relabel c9d3f2404eafbdf6e NearLeaf.g20 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @NearLeaf.boundg20) (by decide)

theorem cdbd496868d0b529b : Universal (edge c4bb70e681c145d41) 10 :=
  LeafCertificates.relabel c4bb70e681c145d41 NearLeaf.g21 ([1, 2, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem c37689c9c0f4d7144 : Universal (edge c7f91bc8f23d804c8) 6 :=
  LeafCertificates.relabel c7f91bc8f23d804c8 NearLeaf.g44 ([5, 1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem c1e6109e2a7e284a3 : Universal (edge c6ff3a00a07d5b357) 11 :=
  LeafCertificates.relabel c6ff3a00a07d5b357 PureSites.g2075 ([1, 0, 2, 3, 6, 5, 7, 8, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem c0d9f7fc88da4ac43 : Universal (edge cc5fdeacce5ebe680) 16 :=
  LeafCertificates.relabel cc5fdeacce5ebe680 PendantCases.g187 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg187) (by decide)

theorem c15108f710bfea824 : Universal (edge cea7a6733ce67af7c) 11 :=
  LeafCertificates.relabel cea7a6733ce67af7c PendantCases.g825 ([6, 0, 1, 2, 3, 7, 8, 9, 4, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg825) (by decide)

theorem c8c8e71052123d157 : Universal (edge ca394e484feff8d2f) 12 :=
  LeafCertificates.relabel ca394e484feff8d2f DeferredCases.g15 ([7, 0, 2, 3, 4, 6, 8, 9, 10, 1, 5]).get false (by decide) (by decide) (by exact @DeferredCases.boundg15) (by decide)

theorem c961a1b9b6790a2f7 : Universal (edge cf0e5a0877432669e) 10 :=
  LeafCertificates.relabel cf0e5a0877432669e NearLeaf.g20 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg20) (by decide)

theorem cbeda12f38d7e4faa : Universal (edge c44e08c263e805d09) 11 :=
  LeafCertificates.relabel c44e08c263e805d09 ShortGaps.g567 ([8, 1, 0, 2, 3, 5, 6, 7, 9, 4]).get false (by decide) (by decide) (by exact @ShortGaps.boundg567) (by decide)

theorem ca50dab52ff141f32 : Universal (edge c5c9b8f5efd202621) 8 :=
  LeafCertificates.relabel c5c9b8f5efd202621 DeferredCases.g45 ([0, 2, 3, 4, 5, 1]).get true (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem ce7a12374f1d9759f : Universal (edge c3ff229ff4fee737b) 10 :=
  LeafCertificates.relabel c3ff229ff4fee737b NearLeaf.g21 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem ccb9831de9f7334f3 : Universal (edge c146612d0fa55d115) 13 :=
  LeafCertificates.relabel c146612d0fa55d115 PendantCases.g872 ([7, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg872) (by decide)

theorem c0e25ec4219eb3351 : Universal (edge ca7ff40f1f079d6ab) 8 :=
  LeafCertificates.relabel ca7ff40f1f079d6ab PortBatch.g802 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem c88f2e7a342921fa6 : Universal (edge c8751ee0c1ef07142) 11 :=
  LeafCertificates.relabel c8751ee0c1ef07142 PendantCases.g671 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg671) (by decide)

theorem ca5f757df4ddc3b52 : Universal (edge cd344c1dcc8319435) 11 :=
  LeafCertificates.relabel cd344c1dcc8319435 ShortGaps.g370 ([1, 0, 2, 3, 5, 6, 4]).get true (by decide) (by decide) (by exact @ShortGaps.boundg370) (by decide)

theorem c74ec41f4a4b003e9 : Universal (edge cc8247951e4d45caa) 15 :=
  LeafCertificates.relabel cc8247951e4d45caa PendantCases.g867 ([8, 0, 1, 2, 3, 4, 6, 7, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg867) (by decide)

theorem c2080e6c5289906f0 : Universal (edge c4db1e45658ea882f) 13 :=
  LeafCertificates.relabel c4db1e45658ea882f PendantCases.g770 ([0, 1, 2, 3, 4, 6, 7, 5]).get false (by decide) (by decide) (by exact @PendantCases.boundg770) (by decide)

theorem c2cabdc2170089089 : Universal (edge cba44283196c34263) 8 :=
  LeafCertificates.relabel cba44283196c34263 LeafTrials.g21 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @LeafTrials.boundg21) (by decide)

def s30cost (r t : ℕ) : ℕ :=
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
  if r=1 ∧ t=2 then 0 else
  if r=2 ∧ t=2 then 0 else
  if r=0 ∧ t=3 then 0 else
  max (s30coreCost t) (7-(r+2*t))

theorem c071465f7a8b97d7f : Universal (edge cf78e8796a35f73e6) 12 :=
  LeafCertificates.relabel cf78e8796a35f73e6 PortBatch.g364 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg364) (by decide)

theorem c0b033d90cc63bfc9 : Universal (edge c24fcced8f2a8fb0e) 11 :=
  LeafCertificates.relabel c24fcced8f2a8fb0e PortBatch.g623 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg623) (by decide)

theorem c88596e19210ddeab : Universal (edge c94e1419f57c5c8e4) 11 :=
  LeafCertificates.relabel c94e1419f57c5c8e4 PureSites.g2075 ([6, 5, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem c6e65cb480d534c6c : Universal (edge ce7947ca6cbb01957) 8 :=
  LeafCertificates.relabel ce7947ca6cbb01957 DeferredCases.g20 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg20) (by decide)

theorem cc7fbac795541b319 : Universal (edge c0f3766fcf5aaafc3) 13 :=
  LeafCertificates.relabel c0f3766fcf5aaafc3 PendantCases.g631 ([1, 0, 2, 3, 4, 5, 7, 8, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg631) (by decide)

theorem c819b376f8e09ec25 : Universal (edge c7662d9125a9b8abc) 11 :=
  LeafCertificates.relabel c7662d9125a9b8abc PendantCorners09.g48 ([1, 0, 3, 4, 5, 6, 2, 7]).get false (by decide) (by decide) (by exact @PendantCorners09.boundg48) (by decide)

theorem cc4de1baef3cfa3b5 : Universal (edge c2a02d15745388150) 3 :=
  LeafCertificates.relabel c2a02d15745388150 NearLeaf.g28 ([0, 2, 1]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

theorem c7d8c36b548ff524e : Universal (edge c0b834e73e7c7248d) 10 :=
  LeafCertificates.relabel c0b834e73e7c7248d PendantCorners59.g54 ([6, 0, 1, 2, 3, 8, 7, 4, 5]).get true (by decide) (by decide) (by exact @PendantCorners59.boundg54) (by decide)

theorem cc0fa0c4ba2ae88fa : Universal (edge c49eacb60d09b1ba6) 14 :=
  LeafCertificates.relabel c49eacb60d09b1ba6 PureSites.g571 ([0, 6, 8, 9, 10, 1, 2, 3, 4, 5, 11, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg571) (by decide)

theorem c3d2c948c34660b2c : Universal (edge c53cfacb9f363d2cb) 9 :=
  LeafCertificates.relabel c53cfacb9f363d2cb PortBatch.g335 ([0, 4, 3, 5, 6, 1, 2, 8, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg335) (by decide)

theorem c30cc34a4d855f2f1 : Universal (edge c624cec23a12aba71) 5 :=
  LeafCertificates.relabel c624cec23a12aba71 PortBatch.g350 ([1, 2, 3, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem cb437d1001207c9e0 : Universal (edge c394b89dcfd0e1655) 6 :=
  LeafCertificates.relabel c394b89dcfd0e1655 PortBatch.g389 ([0, 4, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

theorem c2d61e62ad561f4c9 : Universal (edge cb73f140a3b2507b2) 14 :=
  LeafCertificates.relabel cb73f140a3b2507b2 PendantCorners08.g83 ([5, 0, 1, 2, 7, 8, 6, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg83) (by decide)

theorem c7e6c3cb982081cff : Universal (edge c81dc28ffaecd895c) 5 :=
  LeafCertificates.relabel c81dc28ffaecd895c PortBatch.g393 ([0, 1, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

theorem caefb23bdf90d401a : Universal (edge c6dc4abf587ed2606) 11 :=
  LeafCertificates.relabel c6dc4abf587ed2606 ShortGaps.g492 ([2, 3, 0, 4, 5, 1, 7, 8, 6]).get true (by decide) (by decide) (by exact @ShortGaps.boundg492) (by decide)

theorem c3f29815d59632cf7 : Universal (edge c3518873437dacf80) 13 :=
  LeafCertificates.relabel c3518873437dacf80 PendantCases.g769 ([0, 2, 3, 4, 5, 1, 7, 8, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg769) (by decide)

def s31cost (r t : ℕ) : ℕ :=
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
  max (s31coreCost t) (6-(r+2*t))

theorem c3eba69990323f194 : Universal (edge cced7fa52ed244ef3) 10 :=
  LeafCertificates.relabel cced7fa52ed244ef3 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem c74e2be88838440ef : Universal (edge c4d8530e01fd9d800) 11 :=
  LeafCertificates.relabel c4d8530e01fd9d800 PureSites.g901 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg901) (by decide)

theorem ca10c7c18e2a7d5d8 : Universal (edge c0e8d4f4507eb3380) 5 :=
  LeafCertificates.relabel c0e8d4f4507eb3380 PortBatch.g314 ([2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem ceb7c54772219242e : Universal (edge ca2e9cee8f5e348e0) 7 :=
  LeafCertificates.relabel ca2e9cee8f5e348e0 NearLeaf.g26 ([0, 2, 3, 4, 5, 1, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

theorem c4208200fabb9fb45 : Universal (edge c6e602062218fca44) 11 :=
  LeafCertificates.relabel c6e602062218fca44 NearLeaf.g32 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10]).get true (by decide) (by decide) (by exact @NearLeaf.boundg32) (by decide)

theorem ca81b825583c63518 : Universal (edge cac2e0e272f73c3cd) 6 :=
  LeafCertificates.relabel cac2e0e272f73c3cd PortBatch.g105 ([0, 2, 3, 4, 5, 1]).get true (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

theorem ce329430a56404e07 : Universal (edge c63135dbd0d8b2e2f) 9 :=
  LeafCertificates.relabel c63135dbd0d8b2e2f PortBatch.g376 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

theorem c15047ceb40015a38 : Universal (edge cd28f39cff1c33429) 7 :=
  LeafCertificates.relabel cd28f39cff1c33429 PortBatch.g315 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

theorem c1c8113509bdde171 : Universal (edge cb4bda92ee48c9303) 11 :=
  LeafCertificates.relabel cb4bda92ee48c9303 NearLeaf.g145 ([1, 0, 2, 3, 5, 4, 6, 7, 8]).get true (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem cd78098950666c752 : Universal (edge c1fb1d3e6d9768e45) 15 :=
  LeafCertificates.relabel c1fb1d3e6d9768e45 PureSites.g2126 ([8, 5, 6, 1, 2, 3, 4, 0, 10, 11, 12, 13, 9, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2126) (by decide)

theorem c80d8b99f1b9607cc : Universal (edge c56b9103356ac3d65) 11 :=
  LeafCertificates.relabel c56b9103356ac3d65 PortBatch.g775 ([0, 5, 6, 1, 2, 3, 4, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem cc4893e1eaa5a0e0c : Universal (edge c0ca86cbcbef84922) 11 :=
  LeafCertificates.relabel c0ca86cbcbef84922 NearLeaf.g137 ([1, 0, 2, 3, 5, 4, 6, 7, 8]).get true (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

theorem c26c8efd88f2d897f : Universal (edge cf29e20eacd30ef17) 7 :=
  LeafCertificates.relabel cf29e20eacd30ef17 NearLeaf.g26 ([0, 6, 2, 3, 4, 5, 1]).get true (by decide) (by decide) (by exact @NearLeaf.boundg26) (by decide)

theorem c2d302d189b329956 : Universal (edge c138982dd954a3a49) 10 :=
  LeafCertificates.relabel c138982dd954a3a49 PortBatch.g375 ([1, 0, 7, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem c31abb7c240312d3b : Universal (edge c521a78301b56f8cf) 5 :=
  LeafCertificates.relabel c521a78301b56f8cf PortPilot.g21 ([1, 4, 2, 3, 0]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

theorem cc292bdc042281b3a : Universal (edge cee53e1a10a384b38) 10 :=
  LeafCertificates.relabel cee53e1a10a384b38 PureSites.g1015 ([0, 1, 2, 3, 4, 5, 6, 8, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg1015) (by decide)

theorem c4e8010565807208d : Universal (edge c6acc00da7b81bb71) 4 :=
  LeafCertificates.relabel c6acc00da7b81bb71 DeferredCases.g56 ([2, 1, 0, 3]).get true (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem ca222e6b74627f92a : Universal (edge c6c1f209b13adc736) 18 :=
  LeafCertificates.relabel c6c1f209b13adc736 PendantCorners08.g88 ([0, 1, 2, 9, 10, 5, 6, 7, 8, 3, 4]).get false (by decide) (by decide) (by exact @PendantCorners08.boundg88) (by decide)

theorem c11e4fb82de8ebc33 : Universal (edge cb1da3767a41f5432) 10 :=
  LeafCertificates.relabel cb1da3767a41f5432 PureSites.g962 ([0, 1, 2, 3, 4, 5, 6, 9, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg962) (by decide)

theorem c42bc452b4048d9cd : Universal (edge c0e8aafdf62fb351d) 9 :=
  LeafCertificates.relabel c0e8aafdf62fb351d PureSites.g959 ([0, 1, 2, 3, 4, 5, 8, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg959) (by decide)

theorem c76f3a6fa1a6ad213 : Universal (edge c6fb8482666496fd9) 13 :=
  LeafCertificates.relabel c6fb8482666496fd9 PortBatch.g388 ([1, 2, 5, 6, 0, 7, 8, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg388) (by decide)

theorem c744b4ef0563363d5 : Universal (edge cd5ad32408cfa7843) 5 :=
  LeafCertificates.relabel cd5ad32408cfa7843 PortPilot.g21 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

theorem c2e4c4f93468e275b : Universal (edge cbdb6432c453b7d5e) 8 :=
  LeafCertificates.relabel cbdb6432c453b7d5e PortBatch.g428 ([0, 1, 2, 3, 4, 7, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg428) (by decide)

theorem c0f880e7254210ccc : Universal (edge c1cb7c5d648c97669) 4 :=
  LeafCertificates.relabel c1cb7c5d648c97669 PortBatch.g312 ([0, 3, 2, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg312) (by decide)

theorem c4858379464fd4c92 : Universal (edge ce58cf47c29d24e11) 7 :=
  LeafCertificates.relabel ce58cf47c29d24e11 PortBatch.g421 ([0, 1, 2, 3, 6, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg421) (by decide)

theorem ca8ef7f743fae45fe : Universal (edge cfca7f75de8db6186) 10 :=
  LeafCertificates.relabel cfca7f75de8db6186 PendantCases.g521 ([1, 2, 3, 4, 0, 7, 5, 6]).get false (by decide) (by decide) (by exact @PendantCases.boundg521) (by decide)

theorem c0410d93126922818 : Universal (edge cb13bda1c2a89e701) 12 :=
  LeafCertificates.relabel cb13bda1c2a89e701 PendantCases.g797 ([1, 0, 4, 5, 8, 3, 2, 6, 7]).get true (by decide) (by decide) (by exact @PendantCases.boundg797) (by decide)

def s32cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s32coreCost t) (5-(r+2*t))

def s33cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s33coreCost t) (5-(r+2*t))

theorem c71c703c376371d85 : Universal (edge c89a606eb7ff0eb4c) 12 :=
  LeafCertificates.relabel c89a606eb7ff0eb4c DeferredCases.g35 ([1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg35) (by decide)

theorem cee51b86b8094a866 : Universal (edge c2916e06843d848a1) 12 :=
  LeafCertificates.relabel c2916e06843d848a1 NearLeaf.g50 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

theorem c24cebc0df50c45b4 : Universal (edge cd4adac950b1f5cc1) 13 :=
  LeafCertificates.relabel cd4adac950b1f5cc1 PureSites.g116 ([1, 8, 7, 9, 10, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg116) (by decide)

theorem c295e24d7df461775 : Universal (edge cd82401896c73d211) 4 :=
  LeafCertificates.relabel cd82401896c73d211 PortBatch.g8 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem c998b26ae4c401cc9 : Universal (edge cc12a6fff8999a0b7) 12 :=
  LeafCertificates.relabel cc12a6fff8999a0b7 NearLeaf.g50 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @NearLeaf.boundg50) (by decide)

theorem c5d3bc5e2735b5d31 : Universal (edge c48f59527fbb1b07c) 11 :=
  LeafCertificates.relabel c48f59527fbb1b07c NearLeaf.g145 ([1, 0, 2, 3, 5, 4, 6, 7, 8]).get false (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

theorem c9eedf0a4ded1f39b : Universal (edge c071fb84138de8940) 13 :=
  LeafCertificates.relabel c071fb84138de8940 PureSites.g116 ([1, 8, 7, 9, 10, 2, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg116) (by decide)

theorem cc18f83f9b43600d2 : Universal (edge cdbcc8e02eb4c034f) 11 :=
  LeafCertificates.relabel cdbcc8e02eb4c034f NearLeaf.g137 ([1, 0, 2, 3, 5, 4, 6, 7, 8]).get false (by decide) (by decide) (by exact @NearLeaf.boundg137) (by decide)

theorem c643d4f81e596ca32 : Universal (edge c1a56d70866fdb227) 19 :=
  LeafCertificates.relabel c1a56d70866fdb227 PendantCorners08.g92 ([0, 1, 2, 3, 10, 6, 7, 8, 9, 4, 5, 11]).get true (by decide) (by decide) (by exact @PendantCorners08.boundg92) (by decide)

def s34cost (r t : ℕ) : ℕ :=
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
  max (s34coreCost t) (6-(r+2*t))

def s35cost (r t : ℕ) : ℕ :=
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
  max (s35coreCost t) (6-(r+2*t))

theorem c51a63053c3334be2 : Universal (edge c207edc28326b16a0) 8 :=
  LeafCertificates.relabel c207edc28326b16a0 DeferredCases.g45 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg45) (by decide)

theorem c90691065a4a50364 : Universal (edge c1ee5429682f64333) 13 :=
  LeafCertificates.relabel c1ee5429682f64333 PureSites.g156 ([1, 8, 7, 9, 10, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg156) (by decide)

theorem c653077d00159c1f4 : Universal (edge c7f06bc54320bc4a9) 13 :=
  LeafCertificates.relabel c7f06bc54320bc4a9 PureSites.g156 ([1, 8, 7, 9, 10, 2, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg156) (by decide)

def s36cost (r t : ℕ) : ℕ :=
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
  max (s36coreCost t) (7-(r+2*t))

theorem cc307894e7ac733c9 : Universal (edge c25a34282767cbfc0) 6 :=
  LeafCertificates.relabel c25a34282767cbfc0 NearLeaf.g44 ([0, 5, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg44) (by decide)

theorem c68464053bd157197 : Universal (edge ca6e8a3614f245724) 11 :=
  LeafCertificates.relabel ca6e8a3614f245724 PureSites.g2075 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem c5fe6a33b1b97a62c : Universal (edge cdd5881fd001302d5) 4 :=
  LeafCertificates.relabel cdd5881fd001302d5 PortBatch.g8 ([1, 3, 0, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem c3da9283b68e3e21e : Universal (edge caad81c5ebaf68e2e) 8 :=
  LeafCertificates.relabel caad81c5ebaf68e2e PureSites.g2620 ([5, 7, 6, 2, 1, 3, 4, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg2620) (by decide)

theorem cd91ffb8e84a7e3c8 : Universal (edge cc4904fb143b6ff8f) 8 :=
  LeafCertificates.relabel cc4904fb143b6ff8f NearLeaf.g16 ([2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem c20f17fc173561d2c : Universal (edge c7cb57a8f2ee1029b) 11 :=
  LeafCertificates.relabel c7cb57a8f2ee1029b PureSites.g1720 ([2, 0, 1, 5, 6, 7, 8, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1720) (by decide)

theorem cb1e5c96166b7d73b : Universal (edge c784bb2917b8a7609) 10 :=
  LeafCertificates.relabel c784bb2917b8a7609 NearLeaf.g21 ([2, 0, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @NearLeaf.boundg21) (by decide)

theorem c9997b72a808d16ad : Universal (edge ce14b7c0c249f01b0) 12 :=
  LeafCertificates.relabel ce14b7c0c249f01b0 PureSites.g2452 ([6, 5, 0, 1, 2, 3, 4, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg2452) (by decide)

theorem c5053b1e30e1ee5d9 : Universal (edge c5389f12589978890) 13 :=
  LeafCertificates.relabel c5389f12589978890 PendantCases.g555 ([6, 1, 5, 2, 0, 3, 4, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PendantCases.boundg555) (by decide)

theorem c05e321928f23d297 : Universal (edge cace278a55e72c207) 16 :=
  LeafCertificates.relabel cace278a55e72c207 PortBatch.g643 ([2, 1, 0, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg643) (by decide)

theorem ce06499b03ea0ea0d : Universal (edge c0f42a7bcbba15d71) 10 :=
  LeafCertificates.relabel c0f42a7bcbba15d71 NearLeaf.g149 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg149) (by decide)

theorem ccd290f3070c28204 : Universal (edge cbc1d0e12ece6a446) 10 :=
  LeafCertificates.relabel cbc1d0e12ece6a446 PureSites.g41 ([1, 0, 2, 7, 8, 9, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg41) (by decide)

theorem c01bcb706a58a93a0 : Universal (edge c34ba30f442938e5f) 8 :=
  LeafCertificates.relabel c34ba30f442938e5f NearLeaf.g16 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem c8750927018205d7f : Universal (edge ca81693056254b759) 9 :=
  LeafCertificates.relabel ca81693056254b759 PureSites.g4 ([0, 1, 6, 7, 8, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg4) (by decide)

theorem cc5ba001de1ffd8c8 : Universal (edge c02cc14c5c84a82ab) 10 :=
  LeafCertificates.relabel c02cc14c5c84a82ab PendantCases.g792 ([6, 0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg792) (by decide)

theorem c1efcd1d7c2819c67 : Universal (edge c65e7cadb0bbe655b) 9 :=
  LeafCertificates.relabel c65e7cadb0bbe655b PortBatch.g379 ([4, 1, 0, 2, 3, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem c18a9bf808aa180b1 : Universal (edge c1803a6f0073c91be) 12 :=
  LeafCertificates.relabel c1803a6f0073c91be PendantCases.g778 ([7, 0, 1, 2, 3, 4, 6, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg778) (by decide)

theorem c6decbc4b5520e048 : Universal (edge c37a6290a3344089e) 4 :=
  LeafCertificates.relabel c37a6290a3344089e DeferredCases.g56 ([2, 1, 3, 0]).get true (by decide) (by decide) (by exact @DeferredCases.boundg56) (by decide)

theorem ca518bc10d2b143f6 : Universal (edge cfb2580ddc7b7e31c) 9 :=
  LeafCertificates.relabel cfb2580ddc7b7e31c ShortGaps.g488 ([2, 1, 3, 0, 4, 5, 7, 6]).get true (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem c82267ebfa7a82bbd : Universal (edge cd2f27f18c7f00692) 12 :=
  LeafCertificates.relabel cd2f27f18c7f00692 PureSites.g171 ([2, 0, 1, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg171) (by decide)

theorem c2938e228a1d0fad0 : Universal (edge c5e0879868d54599a) 3 :=
  LeafCertificates.relabel c5e0879868d54599a DeferredCases.g82 ([2, 0, 1]).get false (by decide) (by decide) (by exact @DeferredCases.boundg82) (by decide)

theorem cf9c49d22b1bf9530 : Universal (edge cf0e865b3e17bb82a) 13 :=
  LeafCertificates.relabel cf0e865b3e17bb82a PendantCases.g872 ([7, 0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PendantCases.boundg872) (by decide)

theorem ced92ef259ae94775 : Universal (edge ccc69094f58b0e629) 15 :=
  LeafCertificates.relabel ccc69094f58b0e629 PendantCases.g867 ([8, 0, 1, 2, 3, 4, 6, 7, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg867) (by decide)

theorem cdaf4d2c6cc1d1fcc : Universal (edge c172e4b305cc7c09e) 4 :=
  LeafCertificates.relabel c172e4b305cc7c09e DeferredCases.g81 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @DeferredCases.boundg81) (by decide)

theorem c3aefcf075e036cc5 : Universal (edge c97655afd089ea702) 5 :=
  LeafCertificates.relabel c97655afd089ea702 DeferredCases.g96 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @DeferredCases.boundg96) (by decide)

theorem cbf888bf0e466567a : Universal (edge c4c4db928cc69363a) 12 :=
  LeafCertificates.relabel c4c4db928cc69363a ShortGaps.g670 ([1, 0, 9, 2, 6, 7, 8, 3, 4, 5]).get false (by decide) (by decide) (by exact @ShortGaps.boundg670) (by decide)

def s37cost (r t : ℕ) : ℕ :=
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
  max (s37coreCost t) (7-(r+2*t))

theorem c78757712177fce46 : Universal (edge c361bcc517ad82eae) 8 :=
  LeafCertificates.relabel c361bcc517ad82eae PortBatch.g130 ([0, 6, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

theorem c6ea225e13250ad2f : Universal (edge c74f2fd5e23d30d90) 4 :=
  LeafCertificates.relabel c74f2fd5e23d30d90 DeferredCases.g49 ([1, 0, 2]).get true (by decide) (by decide) (by exact @DeferredCases.boundg49) (by decide)

def c7e193bb10aad6565 : Rooting (rev (edge c5ea9a8f7d3e4ea07)) :=
  ⟨1,([3, 1, 1, 2, 1, 4, 5, 5, 1, 8, 8, 8, 8]).get,([3, 0, 1, 2, 1, 2, 3, 3, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def cad767157484ff452 : Rooting (rev (edge c69306e584706a449)) :=
  ⟨1,([3, 1, 1, 2, 1, 4, 5, 5, 1, 8, 8, 8, 8, 0]).get,([3, 0, 1, 2, 1, 2, 3, 3, 1, 2, 2, 2, 2, 4]).get,rfl,by decide,by decide,by decide⟩

theorem ceb56d5d8b3147efc : Universal (edge c93fa9f550aafe475) 15 :=
  LeafCertificates.relabel c93fa9f550aafe475 PendantCases.g566 ([6, 1, 5, 0, 2, 3, 4, 11, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @PendantCases.boundg566) (by decide)

theorem ce66895e72d07ffb7 : Universal (edge c280c211e29e95727) 6 :=
  LeafCertificates.relabel c280c211e29e95727 DeferredCases.g5 ([4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @DeferredCases.boundg5) (by decide)

theorem c5e0e7ff272e9a620 : Universal (edge ced1eb3602a936f50) 11 :=
  LeafCertificates.relabel ced1eb3602a936f50 NearLeaf.g145 ([4, 5, 6, 7, 1, 0, 2, 3, 8]).get true (by decide) (by decide) (by exact @NearLeaf.boundg145) (by decide)

def s38cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s38coreCost t) (5-(r+2*t))

theorem c33c983bf9a8ab20e : Universal (edge c012b2160a7da218b) 10 :=
  LeafCertificates.relabel c012b2160a7da218b PureSites.g137 ([2, 0, 1, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

theorem c8fc986954c18070c : Universal (edge ca1adcf5dbbb80729) 4 :=
  LeafCertificates.relabel ca1adcf5dbbb80729 PortBatch.g8 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem cd5f34d4c1d0dc781 : Universal (edge c0ac9ebeb5919fe52) 11 :=
  LeafCertificates.relabel c0ac9ebeb5919fe52 PureSites.g2010 ([2, 3, 0, 1, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg2010) (by decide)

theorem c18e279c6c10ce740 : Universal (edge c941de98bb01cb108) 8 :=
  LeafCertificates.relabel c941de98bb01cb108 PureSites.g2620 ([6, 0, 5, 2, 1, 3, 4, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2620) (by decide)

theorem c53a294286700da83 : Universal (edge c3b3c7c3bf154c261) 11 :=
  LeafCertificates.relabel c3b3c7c3bf154c261 NearLeaf.g123 ([1, 8, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg123) (by decide)

theorem c4b7d845c3930b02d : Universal (edge cc4d335fda7925c0e) 12 :=
  LeafCertificates.relabel cc4d335fda7925c0e PureSites.g2492 ([6, 5, 0, 1, 2, 3, 4, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg2492) (by decide)

theorem cd2492452e96fd7c5 : Universal (edge c1e05461cb8b3aad5) 12 :=
  LeafCertificates.relabel c1e05461cb8b3aad5 DeferredCases.g29 ([2, 0, 1, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @DeferredCases.boundg29) (by decide)

theorem cbbf4991c1b0fd9d4 : Universal (edge c3b0f123aaa6b3031) 5 :=
  LeafCertificates.relabel c3b0f123aaa6b3031 PilotChildren.g854 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg854) (by decide)

theorem c57b6c9d4189468ba : Universal (edge cb073d086e392e54b) 8 :=
  LeafCertificates.relabel cb073d086e392e54b PilotChildren.g862 ([4, 5, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem c6d0ac189fb348430 : Universal (edge cfbb457d060ee95f4) 7 :=
  LeafCertificates.relabel cfbb457d060ee95f4 PortPilot.g64 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem cf65c2a50a3752bce : Universal (edge c54ab743c6c2f1e53) 9 :=
  LeafCertificates.relabel c54ab743c6c2f1e53 PureSites.g1207 ([6, 1, 0, 7, 8, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1207) (by decide)

theorem c31c0e2efb931046a : Universal (edge c3a7fc0ee7c319d22) 10 :=
  LeafCertificates.relabel c3a7fc0ee7c319d22 PureSites.g136 ([3, 0, 1, 4, 5, 6, 7, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg136) (by decide)

def s39cost (r t : ℕ) : ℕ :=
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
  max (s39coreCost t) (7-(r+2*t))

theorem c77f227813bfb9602 : Universal (edge cb5100987efd608fd) 8 :=
  LeafCertificates.relabel cb5100987efd608fd PortBatch.g528 ([1, 0, 7, 3, 2, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg528) (by decide)

theorem cd8753a6bb94e4d3c : Universal (edge cb818350f12872577) 4 :=
  LeafCertificates.relabel cb818350f12872577 PortBatch.g8 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg8) (by decide)

theorem c1fc7839e952043b9 : Universal (edge cdec21c844b0a870c) 11 :=
  LeafCertificates.relabel cdec21c844b0a870c PureSites.g2075 ([5, 6, 7, 8, 1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2075) (by decide)

theorem cba2842b6c4153e2c : Universal (edge cd94353972522695a) 12 :=
  LeafCertificates.relabel cd94353972522695a PendantCases.g56 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PendantCases.boundg56) (by decide)

def s40cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s40coreCost t) (5-(r+2*t))

theorem ce49700d146c38565 : Universal (edge c034e81624713aca2) 6 :=
  LeafCertificates.relabel c034e81624713aca2 PortPilot.g15 ([0, 5, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

theorem cf389a4a46425af73 : Universal (edge c0c8116f4b9446996) 8 :=
  LeafCertificates.relabel c0c8116f4b9446996 PureSites.g1855 ([0, 5, 6, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg1855) (by decide)

theorem c597c45ced89755ef : Universal (edge c595de25b906ffd25) 7 :=
  LeafCertificates.relabel c595de25b906ffd25 PortBatch.g257 ([5, 4, 6, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg257) (by decide)

theorem c5001b5a4731e4c70 : Universal (edge ca0f74dc11734e0c7) 5 :=
  LeafCertificates.relabel ca0f74dc11734e0c7 PortBatch.g350 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem c0812bfa450affebf : Universal (edge c28acfe308621d145) 10 :=
  LeafCertificates.relabel c28acfe308621d145 AllSeventy.g168 ([9, 0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @AllSeventy.boundg168) (by decide)

theorem cb0b175a102fe310f : Universal (edge c2067a12f59fcee88) 5 :=
  LeafCertificates.relabel c2067a12f59fcee88 PilotChildren.g739 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @PilotChildren.boundg739) (by decide)

theorem cc342ca3d2da65c41 : Universal (edge c780957433c58d711) 6 :=
  LeafCertificates.relabel c780957433c58d711 PortBatch.g245 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg245) (by decide)

theorem c4e0935358eecc48e : Universal (edge c47c2d2febe6c0128) 11 :=
  LeafCertificates.relabel c47c2d2febe6c0128 PilotChildren.g460 ([8, 7, 3, 4, 5, 6, 0, 1, 2, 9]).get true (by decide) (by decide) (by exact @PilotChildren.boundg460) (by decide)

theorem cd0a12fa68bfb5cd1 : Universal (edge c2c314f7b3153c130) 9 :=
  LeafCertificates.relabel c2c314f7b3153c130 PendantCorners06.g55 ([6, 1, 0, 7, 8, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PendantCorners06.boundg55) (by decide)

theorem c27ddb57d348ce8ec : Universal (edge cdfa25b90eaed10a1) 12 :=
  LeafCertificates.relabel cdfa25b90eaed10a1 PortBatch.g461 ([4, 5, 6, 8, 9, 10, 0, 1, 2, 3, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg461) (by decide)

def s41cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s41coreCost t) (5-(r+2*t))

theorem c2e762c9b13208d3d : Universal (edge c147beb9bb9d8fad7) 4 :=
  LeafCertificates.relabel c147beb9bb9d8fad7 PortPilot.g29 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem c862e26e5eb956ad3 : Universal (edge cae1a3bbdcfafa9cb) 9 :=
  LeafCertificates.relabel cae1a3bbdcfafa9cb PureSites.g1385 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1385) (by decide)

theorem c67af0a0337f66fbc : Universal (edge c92db8536e87fcf72) 10 :=
  LeafCertificates.relabel c92db8536e87fcf72 PureSites.g137 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg137) (by decide)

def ca6070c5fff1450fd : Rooting (rev (edge cce6c214f9be77f04)) :=
  ⟨1,([12, 1, 1, 2, 3, 4, 4, 1, 7, 8, 9, 9, 1]).get,([2, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 4, 1]).get,rfl,by decide,by decide,by decide⟩

def cf60d51f8071b2e21 : Rooting (rev (edge cb158cdb2caa8dd6b)) :=
  ⟨1,([12, 1, 1, 2, 3, 4, 4, 1, 7, 8, 9, 9, 1, 0]).get,([2, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 4, 1, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c6c64f96cbb0a172e : Universal (edge c38e4f5e8293cd484) 11 :=
  LeafCertificates.relabel c38e4f5e8293cd484 PortBatch.g580 ([8, 7, 6, 5, 9, 0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg580) (by decide)

theorem c841a34b35e76a201 : Universal (edge cca39c7de4ad11676) 7 :=
  LeafCertificates.relabel cca39c7de4ad11676 PortPilot.g64 ([1, 4, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem cb7138dbaca0f1443 : Universal (edge c0eaa6a09a6905406) 7 :=
  LeafCertificates.relabel c0eaa6a09a6905406 PortBatch.g584 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg584) (by decide)

theorem ca167a33c1f4df910 : Universal (edge c99e2fdd448761175) 8 :=
  LeafCertificates.relabel c99e2fdd448761175 PilotChildren.g862 ([5, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem c5a4e2cacbd740d04 : Universal (edge c2ccf8d9a4f042fd1) 7 :=
  LeafCertificates.relabel c2ccf8d9a4f042fd1 PortPilot.g64 ([4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem ca9f126e8a8c7de1b : Universal (edge cfbbb6da0e3949314) 11 :=
  LeafCertificates.relabel cfbbb6da0e3949314 PilotChildren.g460 ([8, 0, 1, 2, 9, 7, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PilotChildren.boundg460) (by decide)

theorem c57cd45e897afaf52 : Universal (edge cc7fecc34dec86e67) 4 :=
  LeafCertificates.relabel cc7fecc34dec86e67 PortPilot.g12 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg12) (by decide)

theorem ce34f4360bdf75824 : Universal (edge c0345d5e6034a0fd3) 6 :=
  LeafCertificates.relabel c0345d5e6034a0fd3 PilotChildren.g738 ([1, 0, 4, 2, 3, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg738) (by decide)

theorem c52f97a4ba18699df : Universal (edge ce00b8c25ce2a9375) 4 :=
  LeafCertificates.relabel ce00b8c25ce2a9375 PortPilot.g29 ([1, 2, 0, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem c852c09fa04a2dcfb : Universal (edge cbbdbb9dc3ed2610b) 5 :=
  LeafCertificates.relabel cbbdbb9dc3ed2610b PortPilot.g27 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

theorem c97c2f55ba95d6848 : Universal (edge c10aa6f708cf58151) 5 :=
  LeafCertificates.relabel c10aa6f708cf58151 PortBatch.g585 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg585) (by decide)

theorem c9d518996eb24d183 : Universal (edge c55ad0d5b32c42138) 9 :=
  LeafCertificates.relabel c55ad0d5b32c42138 ShortGaps.g488 ([2, 1, 7, 3, 0, 4, 5, 6]).get true (by decide) (by decide) (by exact @ShortGaps.boundg488) (by decide)

theorem c47e197cd5002476d : Universal (edge c2be3f1fb4d0a7a48) 5 :=
  LeafCertificates.relabel c2be3f1fb4d0a7a48 NearLeaf.g142 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @NearLeaf.boundg142) (by decide)

theorem c6bd4746d9c01b7a4 : Universal (edge cb8aff8ea3637e1fe) 5 :=
  LeafCertificates.relabel cb8aff8ea3637e1fe PortPilot.g20 ([4, 0, 1, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

theorem c8a7edd375b315016 : Universal (edge c0559f0fc123a0f0c) 3 :=
  LeafCertificates.relabel c0559f0fc123a0f0c NearLeaf.g28 ([0, 1, 2]).get false (by decide) (by decide) (by exact @NearLeaf.boundg28) (by decide)

theorem cec0458eb2b9b73f9 : Universal (edge ca0d771b68b573599) 7 :=
  LeafCertificates.relabel ca0d771b68b573599 PilotChildren.g830 ([4, 5, 0, 1, 3, 2]).get false (by decide) (by decide) (by exact @PilotChildren.boundg830) (by decide)

theorem c25a020e1a41ffef7 : Universal (edge c676a08db7526f78d) 5 :=
  LeafCertificates.relabel c676a08db7526f78d PortBatch.g518 ([1, 0, 3, 2, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def s42cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s42coreCost t) (5-(r+2*t))

theorem ccd00be39ba661236 : Universal (edge c34528b204d6d708e) 8 :=
  LeafCertificates.relabel c34528b204d6d708e NearLeaf.g16 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem ce401ffb7ae136b53 : Universal (edge cbb696de254fde034) 6 :=
  LeafCertificates.relabel cbb696de254fde034 PortBatch.g306 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg306) (by decide)

theorem c4b26985d28897a4f : Universal (edge c353b3d79c8d7aee9) 12 :=
  LeafCertificates.relabel c353b3d79c8d7aee9 PureSites.g1420 ([10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]).get false (by decide) (by decide) (by exact @PureSites.boundg1420) (by decide)

theorem c07d24bc5f9bf24bb : Universal (edge c0f586ec1a78440ac) 4 :=
  LeafCertificates.relabel c0f586ec1a78440ac PortPilot.g29 ([1, 3, 0, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem c8aa9d66f68265eb7 : Universal (edge caaec4a267b523002) 6 :=
  LeafCertificates.relabel caaec4a267b523002 PilotChildren.g793 ([3, 1, 0, 4, 2, 5]).get false (by decide) (by decide) (by exact @PilotChildren.boundg793) (by decide)

theorem c189a949350befae5 : Universal (edge c50535efe53320206) 11 :=
  LeafCertificates.relabel c50535efe53320206 PortBatch.g562 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg562) (by decide)

theorem ce31f187b17f6f371 : Universal (edge c86654c5068552f0f) 10 :=
  LeafCertificates.relabel c86654c5068552f0f PortBatch.g341 ([3, 2, 1, 0, 7, 8, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg341) (by decide)

theorem cc2710f04d32b7a2c : Universal (edge c30bcd248b9ad30f2) 19 :=
  LeafCertificates.relabel c30bcd248b9ad30f2 PureSites.g1414 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1414) (by decide)

theorem c348a44b3e8acd11f : Universal (edge c0f2fc5f9b9475ce0) 12 :=
  LeafCertificates.relabel c0f2fc5f9b9475ce0 PortBatch.g461 ([4, 0, 1, 2, 3, 5, 6, 8, 9, 10, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg461) (by decide)

theorem cbcad2ae792ea63b9 : Universal (edge c8807c1ece78be7da) 6 :=
  LeafCertificates.relabel c8807c1ece78be7da PortBatch.g111 ([0, 2, 5, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg111) (by decide)

theorem cba6e55a7c99b0571 : Universal (edge cc0d28fdd0f709c6b) 7 :=
  LeafCertificates.relabel cc0d28fdd0f709c6b PortPilot.g9 ([0, 6, 2, 1, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def s43cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s43coreCost t) (5-(r+2*t))

def c1db826ac558acfef : Rooting (rev (edge c31f6c43463d4301a)) :=
  ⟨1,([12, 1, 1, 2, 3, 4, 4, 1, 7, 8, 9, 8, 1]).get,([2, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1]).get,rfl,by decide,by decide,by decide⟩

def ca86f3ec9f5b7be17 : Rooting (rev (edge c42a968e0b27f30f5)) :=
  ⟨1,([12, 1, 1, 2, 3, 4, 4, 1, 7, 8, 9, 8, 1, 0]).get,([2, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1, 3]).get,rfl,by decide,by decide,by decide⟩

theorem ca0d623bc6f942077 : Universal (edge cbae3feb513102b2d) 11 :=
  LeafCertificates.relabel cbae3feb513102b2d PureSites.g1363 ([6, 0, 1, 2, 3, 4, 5, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg1363) (by decide)

theorem c880defba1914d60c : Universal (edge cbfa326a20acdc113) 8 :=
  LeafCertificates.relabel cbfa326a20acdc113 NearLeaf.g16 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem c2285942f081c846a : Universal (edge cb6d96e8530b894e1) 12 :=
  LeafCertificates.relabel cb6d96e8530b894e1 PortBatch.g558 ([5, 6, 7, 8, 9, 3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg558) (by decide)

theorem c3e37c52051011f38 : Universal (edge cd43ab3c35dd7935e) 12 :=
  LeafCertificates.relabel cd43ab3c35dd7935e PortBatch.g4 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg4) (by decide)

theorem ce37964240f60e4cc : Universal (edge c783d8d42ca6d47e1) 10 :=
  LeafCertificates.relabel c783d8d42ca6d47e1 PureSites.g136 ([0, 3, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg136) (by decide)

def s44cost (r t : ℕ) : ℕ :=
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
  max (s44coreCost t) (7-(r+2*t))

theorem cd96502d4930dfc7c : Universal (edge cd2f8d1b79072dd7f) 12 :=
  LeafCertificates.relabel cd2f8d1b79072dd7f PureSites.g1521 ([4, 3, 2, 1, 5, 6, 7, 8, 9, 10, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1521) (by decide)

def c2c630f56c876d35c : Rooting (rev (edge cdabdd0480ba06589)) :=
  ⟨1,([12, 1, 1, 2, 3, 4, 4, 1, 7, 8, 9, 8, 1]).get,([2, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1]).get,rfl,by decide,by decide,by decide⟩

def c42030caf2058b6d8 : Rooting (rev (edge c4efb03b1b51c2bfa)) :=
  ⟨1,([12, 1, 1, 2, 3, 4, 4, 1, 7, 8, 9, 8, 1, 0]).get,([2, 0, 1, 2, 3, 4, 4, 1, 2, 3, 4, 3, 1, 3]).get,rfl,by decide,by decide,by decide⟩

theorem c7e6c268fae77ba07 : Universal (edge ca5c1b310ba015983) 12 :=
  LeafCertificates.relabel ca5c1b310ba015983 PortBatch.g756 ([2, 1, 0, 3, 4, 8, 5, 6, 7, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg756) (by decide)

theorem c871379f5f095b5b6 : Universal (edge c8e0298990ca309db) 11 :=
  LeafCertificates.relabel c8e0298990ca309db PureSites.g1472 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1472) (by decide)

theorem ca9238a30d2626be9 : Universal (edge c772767b5d9df8168) 7 :=
  LeafCertificates.relabel c772767b5d9df8168 PortPilot.g64 ([2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

def s45cost (r t : ℕ) : ℕ :=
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
  max (s45coreCost t) (6-(r+2*t))

theorem cc0f86e6ab553ee33 : Universal (edge c568f68d1a8440f0b) 8 :=
  LeafCertificates.relabel c568f68d1a8440f0b PureSites.g1739 ([0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg1739) (by decide)

theorem cf17b60b9293016ec : Universal (edge c4319013caf46d86a) 8 :=
  LeafCertificates.relabel c4319013caf46d86a NearLeaf.g16 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @NearLeaf.boundg16) (by decide)

theorem c77c5a94494286bbe : Universal (edge c311c95786471adf1) 7 :=
  LeafCertificates.relabel c311c95786471adf1 PortPilot.g86 ([6, 4, 0, 1, 2, 3, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

theorem c7122b743e5ebc906 : Universal (edge cdf21d382f568d3f1) 12 :=
  LeafCertificates.relabel cdf21d382f568d3f1 PureSites.g2466 ([7, 0, 1, 2, 3, 4, 5, 6, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2466) (by decide)

theorem cc98eb52b900c955f : Universal (edge c5dd783aab561f81a) 8 :=
  LeafCertificates.relabel c5dd783aab561f81a PortBatch.g586 ([4, 3, 2, 1, 0, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg586) (by decide)

theorem c23527f3d1116a5c5 : Universal (edge c9ca3f520992d01de) 8 :=
  LeafCertificates.relabel c9ca3f520992d01de PureSites.g1739 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1739) (by decide)

theorem c161b267a452d3867 : Universal (edge caa11799c3a688485) 12 :=
  LeafCertificates.relabel caa11799c3a688485 PortBatch.g572 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg572) (by decide)

def s46cost (r t : ℕ) : ℕ :=
  if r=0 ∧ t=0 then 0 else
  if r=1 ∧ t=0 then 0 else
  if r=2 ∧ t=0 then 0 else
  if r=3 ∧ t=0 then 0 else
  if r=4 ∧ t=0 then 0 else
  if r=0 ∧ t=1 then 0 else
  if r=1 ∧ t=1 then 0 else
  if r=2 ∧ t=1 then 0 else
  if r=0 ∧ t=2 then 0 else
  max (s46coreCost t) (5-(r+2*t))

theorem cc959cc3487e55d2f : Universal (edge c6f5b1766a18fc990) 8 :=
  LeafCertificates.relabel c6f5b1766a18fc990 PureSites.g184 ([4, 3, 2, 1, 5, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg184) (by decide)

theorem c98fecefa9ca8977c : Universal (edge c1455d859585dcebc) 8 :=
  LeafCertificates.relabel c1455d859585dcebc PilotChildren.g661 ([5, 6, 2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PilotChildren.boundg661) (by decide)

theorem c566682f05ac16d0e : Universal (edge c7fd8e6cc023d97a4) 9 :=
  LeafCertificates.relabel c7fd8e6cc023d97a4 NearLeaf.g15 ([1, 0, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @NearLeaf.boundg15) (by decide)

theorem c31a37cbb7ed886de : Universal (edge c2579e5396c1563d7) 11 :=
  LeafCertificates.relabel c2579e5396c1563d7 NearLeaf.g123 ([5, 8, 0, 1, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg123) (by decide)

theorem c0c476df98893d82f : Universal (edge cefa23799c5e63e48) 20 :=
  LeafCertificates.relabel cefa23799c5e63e48 PureSites.g19 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg19) (by decide)

theorem c37fac7f61ad892cd : Universal (edge c832253292f8d243d) 17 :=
  LeafCertificates.relabel c832253292f8d243d PureSites.g1843 ([0, 11, 12, 13, 14, 8, 7, 6, 10, 9, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1843) (by decide)

theorem c8f988dedfd8dffda : Universal (edge cc9a2fe62838dd6c5) 10 :=
  LeafCertificates.relabel cc9a2fe62838dd6c5 PureSites.g9 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg9) (by decide)

theorem c1d56350a6516260d : Universal (edge c872998780397928a) 13 :=
  LeafCertificates.relabel c872998780397928a PortBatch.g555 ([0, 1, 2, 3, 4, 8, 7, 6, 5, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg555) (by decide)

def s47cost (r t : ℕ) : ℕ :=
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
  max (s47coreCost t) (7-(r+2*t))

theorem c346a117fa12b4295 : Universal (edge c40028f68132777da) 11 :=
  LeafCertificates.relabel c40028f68132777da PureSites.g1472 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg1472) (by decide)

theorem caf6e06d667b5797b : Universal (edge c933ed1aab9ab1dce) 8 :=
  LeafCertificates.relabel c933ed1aab9ab1dce PortBatch.g586 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg586) (by decide)

theorem cf8f8830627eb70e6 : Universal (edge c6bb25e3c4a77cb4f) 12 :=
  LeafCertificates.relabel c6bb25e3c4a77cb4f PortBatch.g572 ([8, 7, 6, 5, 9, 3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg572) (by decide)

def s48cost (r t : ℕ) : ℕ :=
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
  max (s48coreCost t) (7-(r+2*t))

theorem c6084190c8e7e70e9 : Universal (edge cd90f9223d430b4a6) 5 :=
  LeafCertificates.relabel cd90f9223d430b4a6 PilotChildren.g277 ([3, 0, 1, 4, 2]).get true (by decide) (by decide) (by exact @PilotChildren.boundg277) (by decide)

theorem c93ed568142a2caad : Universal (edge c36c05ec2d06bec65) 8 :=
  LeafCertificates.relabel c36c05ec2d06bec65 PortBatch.g586 ([4, 2, 1, 0, 5, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg586) (by decide)

theorem c125e1fe7632b9bdf : Universal (edge cf1cf68317e7be913) 8 :=
  LeafCertificates.relabel cf1cf68317e7be913 PilotChildren.g862 ([4, 1, 2, 3, 0, 5]).get true (by decide) (by decide) (by exact @PilotChildren.boundg862) (by decide)

theorem c13356b211ba102cf : Universal (edge cf03ed0f1b816dcff) 11 :=
  LeafCertificates.relabel cf03ed0f1b816dcff NearLeaf.g123 ([5, 2, 1, 0, 8, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @NearLeaf.boundg123) (by decide)

theorem cbeff349859b44c79 : Universal (edge cf4983c7147e97df8) 7 :=
  LeafCertificates.relabel cf4983c7147e97df8 NearLeaf.g55 ([2, 3, 4, 1, 0, 6, 5]).get true (by decide) (by decide) (by exact @NearLeaf.boundg55) (by decide)

theorem cb66b0028285dbbec : Universal (edge c72a95c2759a3df72) 13 :=
  LeafCertificates.relabel c72a95c2759a3df72 PortBatch.g32 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @PortBatch.boundg32) (by decide)

theorem c9701d2d8f04f5a53 : Universal (edge c208d5988094fd77a) 19 :=
  LeafCertificates.relabel c208d5988094fd77a PureSites.g1757 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1757) (by decide)

def s49cost (r t : ℕ) : ℕ :=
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
  max (s49coreCost t) (7-(r+2*t))

theorem cb144d1a25d22b7bf : Universal (edge cf3bd109aaa10e85b) 7 :=
  LeafCertificates.relabel cf3bd109aaa10e85b PilotChildren.g222 ([0, 4, 5, 1, 2, 3]).get false (by decide) (by decide) (by exact @PilotChildren.boundg222) (by decide)

theorem cba4a17370979d23b : Universal (edge cca1f74b96e0edf07) 14 :=
  LeafCertificates.relabel cca1f74b96e0edf07 PendantCases.g772 ([10, 0, 1, 7, 2, 3, 4, 5, 6, 8, 9]).get true (by decide) (by decide) (by exact @PendantCases.boundg772) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

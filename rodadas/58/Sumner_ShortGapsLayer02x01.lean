import Sumner_PureSites01
import Sumner_PureSites02
import Sumner_PureSites03
import Sumner_PureSites04
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer01x06
import Sumner_PureSitesLayer01x07
import Sumner_PureSitesLayer01x08
import Sumner_PureSitesLayer01x09
import Sumner_PureSitesLayer01x10
import Sumner_PureSitesLayer01x11
import Sumner_PureSitesLayer01x12
import Sumner_PureSitesLayer01x13
import Sumner_PureSitesLayer01x14
import Sumner_PureSitesLayer01x15
import Sumner_PureSitesLayer01x17
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02
import Sumner_PureSitesLayer02x03
import Sumner_PureSitesLayer02x04
import Sumner_PureSitesLayer02x05
import Sumner_PureSitesLayer03x02
import Sumner_PureSitesLayer03x03
import Sumner_PureSitesLayer03x04
import Sumner_PureSitesLayer04x01
import Sumner_PureSitesLayer04x02
import Sumner_PureSitesLayer05x01
import Sumner_PureSitesLayer05x02
import Sumner_PureSitesLayer06x01
import Sumner_PureSitesLayer06x03
import Sumner_PureSitesLayer07x01
import Sumner_PureSitesLayer07x02
import Sumner_PureSitesLayer08x01
import Sumner_PureSitesLayer08x02
import Sumner_PureSitesLayer09x01
import Sumner_PureSitesLayer09x02
import Sumner_PureSitesLayer12x01
import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1 : Universal (edge g1) 0 :=
  LeafCertificates.relabel g1 PureSites.g3 ([]).get false (by decide) (by decide) (by exact @PureSites.boundg3) (by decide)

theorem boundg2 : Universal (edge g2) 4 :=
  LeafCertificates.relabel g2 PureSites.g6 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg6) (by decide)

theorem boundg6 : Universal (edge g6) 1 :=
  LeafCertificates.relabel g6 PureSites.g13 ([0]).get false (by decide) (by decide) (by exact @PureSites.boundg13) (by decide)

theorem boundg8 : Universal (edge g8) 3 :=
  LeafCertificates.relabel g8 PureSites.g240 ([2, 0, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg240) (by decide)

theorem boundg9 : Universal (edge g9) 4 :=
  LeafCertificates.relabel g9 PureSites.g14 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg14) (by decide)

theorem boundg11 : Universal (edge g11) 4 :=
  LeafCertificates.relabel g11 PureSites.g235 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg235) (by decide)

theorem boundg12 : Universal (edge g12) 3 :=
  LeafCertificates.relabel g12 PureSites.g44 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg44) (by decide)

theorem boundg5 : Universal (edge g5) 4 :=
  LeafCertificates.relabel g5 PureSites.g23 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg23) (by decide)

theorem boundg16 : Universal (edge g16) 6 :=
  LeafCertificates.relabel g16 PortBatch.g6 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg6) (by decide)

theorem boundg18 : Universal (edge g18) 5 :=
  LeafCertificates.relabel g18 PureSites.g12 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg12) (by decide)

theorem boundg19 : Universal (edge g19) 6 :=
  LeafCertificates.relabel g19 PureSites.g1974 ([4, 0, 1, 3, 2, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1974) (by decide)

theorem boundg23 : Universal (edge g23) 2 :=
  LeafCertificates.relabel g23 PureSites.g24 ([0, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg24) (by decide)

theorem boundg25 : Universal (edge g25) 7 :=
  LeafCertificates.relabel g25 PortBatch.g480 ([3, 0, 1, 4, 2, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg480) (by decide)

theorem boundg30 : Universal (edge g30) 7 :=
  LeafCertificates.relabel g30 PortBatch.g936 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg936) (by decide)

theorem boundg31 : Universal (edge g31) 7 :=
  LeafCertificates.relabel g31 PureSites.g398 ([0, 3, 1, 4, 5, 2, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg398) (by decide)

theorem boundg29 : Universal (edge g29) 4 :=
  LeafCertificates.relabel g29 PureSites.g23 ([1, 0, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg23) (by decide)

theorem boundg36 : Universal (edge g36) 6 :=
  LeafCertificates.relabel g36 PureSites.g1092 ([0, 1, 3, 2, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1092) (by decide)

theorem boundg39 : Universal (edge g39) 8 :=
  LeafCertificates.relabel g39 PureSites.g780 ([3, 2, 1, 0, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg780) (by decide)

theorem boundg37 : Universal (edge g37) 10 :=
  LeafCertificates.relabel g37 PureSites.g2707 ([1, 0, 2, 3, 4, 6, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg2707) (by decide)

theorem boundg45 : Universal (edge g45) 6 :=
  LeafCertificates.relabel g45 PureSites.g11 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg11) (by decide)

theorem boundg46 : Universal (edge g46) 4 :=
  LeafCertificates.relabel g46 PureSites.g448 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg448) (by decide)

theorem boundg49 : Universal (edge g49) 3 :=
  LeafCertificates.relabel g49 PureSites.g26 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg26) (by decide)

theorem boundg47 : Universal (edge g47) 8 :=
  LeafCertificates.relabel g47 PureSites.g324 ([3, 0, 1, 4, 5, 6, 2, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg324) (by decide)

theorem boundg43 : Universal (edge g43) 6 :=
  LeafCertificates.relabel g43 PureSites.g11 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg11) (by decide)

theorem boundg54 : Universal (edge g54) 8 :=
  LeafCertificates.relabel g54 PureSites.g896 ([3, 0, 1, 4, 5, 6, 2, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg896) (by decide)

theorem boundg58 : Universal (edge g58) 7 :=
  LeafCertificates.relabel g58 PortBatch.g23 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg23) (by decide)

theorem boundg60 : Universal (edge g60) 10 :=
  LeafCertificates.relabel g60 PortBatch.g323 ([1, 2, 3, 4, 5, 0, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg323) (by decide)

theorem boundg66 : Universal (edge g66) 5 :=
  LeafCertificates.relabel g66 PureSites.g263 ([4, 1, 2, 3, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg263) (by decide)

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 PureSites.g11 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg11) (by decide)

theorem boundg74 : Universal (edge g74) 5 :=
  LeafCertificates.relabel g74 PureSites.g942 ([2, 4, 0, 1, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg942) (by decide)

theorem boundg75 : Universal (edge g75) 9 :=
  LeafCertificates.relabel g75 PureSites.g2359 ([2, 1, 0, 6, 7, 8, 5, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg2359) (by decide)

theorem boundg89 : Universal (edge g89) 8 :=
  LeafCertificates.relabel g89 PureSites.g5 ([3, 2, 1, 0, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg5) (by decide)

theorem boundg90 : Universal (edge g90) 9 :=
  LeafCertificates.relabel g90 PureSites.g1509 ([7, 6, 5, 0, 1, 2, 3, 4, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1509) (by decide)

theorem boundg88 : Universal (edge g88) 14 :=
  LeafCertificates.relabel g88 PureSites.g1508 ([12, 11, 10, 3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 13]).get false (by decide) (by decide) (by exact @PureSites.boundg1508) (by decide)

theorem boundg95 : Universal (edge g95) 5 :=
  LeafCertificates.relabel g95 PureSites.g318 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg318) (by decide)

theorem boundg96 : Universal (edge g96) 13 :=
  LeafCertificates.relabel g96 PureSites.g178 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg178) (by decide)

theorem boundg101 : Universal (edge g101) 5 :=
  LeafCertificates.relabel g101 PureSites.g2319 ([2, 0, 1, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2319) (by decide)

theorem boundg102 : Universal (edge g102) 2 :=
  LeafCertificates.relabel g102 PureSites.g38 ([1, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg38) (by decide)

theorem boundg107 : Universal (edge g107) 7 :=
  LeafCertificates.relabel g107 PureSites.g1079 ([1, 3, 2, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg1079) (by decide)

theorem boundg108 : Universal (edge g108) 7 :=
  LeafCertificates.relabel g108 PureSites.g291 ([2, 0, 3, 4, 5, 1, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg291) (by decide)

theorem boundg106 : Universal (edge g106) 10 :=
  LeafCertificates.relabel g106 PureSites.g1259 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg1259) (by decide)

theorem boundg109 : Universal (edge g109) 19 :=
  LeafCertificates.relabel g109 PureSites.g1250 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PureSites.boundg1250) (by decide)

theorem boundg115 : Universal (edge g115) 8 :=
  LeafCertificates.relabel g115 PureSites.g1979 ([1, 2, 3, 4, 5, 6, 7, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg1979) (by decide)

theorem boundg120 : Universal (edge g120) 6 :=
  LeafCertificates.relabel g120 PortBatch.g542 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg542) (by decide)

theorem boundg122 : Universal (edge g122) 16 :=
  LeafCertificates.relabel g122 PureSites.g1264 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1264) (by decide)

theorem boundg128 : Universal (edge g128) 4 :=
  LeafCertificates.relabel g128 PureSites.g69 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg69) (by decide)

theorem boundg130 : Universal (edge g130) 9 :=
  LeafCertificates.relabel g130 PureSites.g726 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg726) (by decide)

theorem boundg131 : Universal (edge g131) 8 :=
  LeafCertificates.relabel g131 PureSites.g5 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg5) (by decide)

theorem boundg137 : Universal (edge g137) 6 :=
  LeafCertificates.relabel g137 PortBatch.g389 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg389) (by decide)

theorem boundg141 : Universal (edge g141) 10 :=
  LeafCertificates.relabel g141 PureSites.g1286 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1286) (by decide)

theorem boundg145 : Universal (edge g145) 13 :=
  LeafCertificates.relabel g145 PureSites.g1770 ([0, 1, 2, 3, 4, 9, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1770) (by decide)

theorem boundg148 : Universal (edge g148) 7 :=
  LeafCertificates.relabel g148 PureSites.g314 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg314) (by decide)

theorem boundg154 : Universal (edge g154) 10 :=
  LeafCertificates.relabel g154 PureSites.g1331 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1331) (by decide)

theorem boundg160 : Universal (edge g160) 8 :=
  LeafCertificates.relabel g160 PortBatch.g901 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

theorem boundg162 : Universal (edge g162) 12 :=
  LeafCertificates.relabel g162 PureSites.g1468 ([3, 2, 1, 0, 4, 8, 7, 6, 5, 9]).get true (by decide) (by decide) (by exact @PureSites.boundg1468) (by decide)

theorem boundg166 : Universal (edge g166) 6 :=
  LeafCertificates.relabel g166 PureSites.g599 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg599) (by decide)

theorem boundg169 : Universal (edge g169) 9 :=
  LeafCertificates.relabel g169 PortBatch.g822 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg822) (by decide)

theorem boundg176 : Universal (edge g176) 8 :=
  LeafCertificates.relabel g176 PureSites.g1491 ([3, 2, 1, 0, 5, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1491) (by decide)

theorem boundg177 : Universal (edge g177) 13 :=
  LeafCertificates.relabel g177 PureSites.g178 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg178) (by decide)

theorem boundg187 : Universal (edge g187) 12 :=
  LeafCertificates.relabel g187 PureSites.g16 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg16) (by decide)

theorem boundg193 : Universal (edge g193) 4 :=
  LeafCertificates.relabel g193 PureSites.g235 ([1, 0, 3, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg235) (by decide)

theorem boundg190 : Universal (edge g190) 16 :=
  LeafCertificates.relabel g190 PureSites.g1489 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1489) (by decide)

theorem boundg191 : Universal (edge g191) 5 :=
  LeafCertificates.relabel g191 PureSites.g318 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg318) (by decide)

theorem boundg198 : Universal (edge g198) 10 :=
  LeafCertificates.relabel g198 PureSites.g778 ([3, 2, 1, 0, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg778) (by decide)

theorem boundg199 : Universal (edge g199) 7 :=
  LeafCertificates.relabel g199 PureSites.g314 ([2, 1, 0, 4, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg314) (by decide)

theorem boundg204 : Universal (edge g204) 7 :=
  LeafCertificates.relabel g204 PureSites.g314 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg314) (by decide)

theorem boundg207 : Universal (edge g207) 8 :=
  LeafCertificates.relabel g207 PortBatch.g765 ([4, 1, 2, 3, 0, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg765) (by decide)

theorem boundg216 : Universal (edge g216) 5 :=
  LeafCertificates.relabel g216 PureSites.g242 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg242) (by decide)

theorem boundg220 : Universal (edge g220) 10 :=
  LeafCertificates.relabel g220 PureSites.g532 ([2, 1, 0, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg532) (by decide)

theorem boundg221 : Universal (edge g221) 3 :=
  LeafCertificates.relabel g221 PureSites.g44 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg44) (by decide)

theorem boundg230 : Universal (edge g230) 12 :=
  LeafCertificates.relabel g230 PureSites.g1328 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1328) (by decide)

theorem boundg243 : Universal (edge g243) 16 :=
  LeafCertificates.relabel g243 PureSites.g1576 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1576) (by decide)

theorem boundg247 : Universal (edge g247) 12 :=
  LeafCertificates.relabel g247 PureSites.g1567 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1567) (by decide)

theorem boundg257 : Universal (edge g257) 11 :=
  LeafCertificates.relabel g257 PureSites.g1368 ([0, 1, 2, 3, 4, 7, 6, 5, 9, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1368) (by decide)

theorem boundg260 : Universal (edge g260) 16 :=
  LeafCertificates.relabel g260 PureSites.g1672 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg1672) (by decide)

theorem boundg263 : Universal (edge g263) 8 :=
  LeafCertificates.relabel g263 PureSites.g234 ([2, 1, 0, 5, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg234) (by decide)

theorem boundg273 : Universal (edge g273) 10 :=
  LeafCertificates.relabel g273 PureSites.g1703 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1703) (by decide)

theorem boundg278 : Universal (edge g278) 9 :=
  LeafCertificates.relabel g278 PureSites.g1509 ([7, 6, 5, 2, 1, 0, 4, 3, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1509) (by decide)

theorem boundg280 : Universal (edge g280) 6 :=
  LeafCertificates.relabel g280 PureSites.g1974 ([4, 0, 1, 2, 3, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1974) (by decide)

theorem boundg281 : Universal (edge g281) 13 :=
  LeafCertificates.relabel g281 PureSites.g1770 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg1770) (by decide)

theorem boundg289 : Universal (edge g289) 7 :=
  LeafCertificates.relabel g289 PortBatch.g352 ([3, 0, 1, 2, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

theorem boundg292 : Universal (edge g292) 8 :=
  LeafCertificates.relabel g292 PureSites.g5 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg5) (by decide)

theorem boundg295 : Universal (edge g295) 8 :=
  LeafCertificates.relabel g295 PureSites.g5 ([3, 2, 1, 0, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg5) (by decide)

theorem boundg298 : Universal (edge g298) 8 :=
  LeafCertificates.relabel g298 PureSites.g1402 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1402) (by decide)

theorem boundg302 : Universal (edge g302) 10 :=
  LeafCertificates.relabel g302 PureSites.g1703 ([7, 6, 5, 0, 9, 8, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg1703) (by decide)

theorem boundg306 : Universal (edge g306) 5 :=
  LeafCertificates.relabel g306 PureSites.g12 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg12) (by decide)

theorem boundg307 : Universal (edge g307) 6 :=
  LeafCertificates.relabel g307 PureSites.g706 ([1, 2, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg706) (by decide)

theorem boundg305 : Universal (edge g305) 4 :=
  LeafCertificates.relabel g305 PureSites.g69 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg69) (by decide)

theorem boundg308 : Universal (edge g308) 13 :=
  LeafCertificates.relabel g308 PureSites.g1770 ([9, 5, 6, 7, 8, 1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1770) (by decide)

theorem boundg309 : Universal (edge g309) 4 :=
  LeafCertificates.relabel g309 PureSites.g14 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg14) (by decide)

theorem boundg317 : Universal (edge g317) 2 :=
  LeafCertificates.relabel g317 PureSites.g38 ([0, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg38) (by decide)

theorem boundg315 : Universal (edge g315) 7 :=
  LeafCertificates.relabel g315 PureSites.g792 ([1, 3, 4, 5, 6, 0, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg792) (by decide)

theorem boundg326 : Universal (edge g326) 7 :=
  LeafCertificates.relabel g326 PureSites.g211 ([4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg211) (by decide)

theorem boundg331 : Universal (edge g331) 12 :=
  LeafCertificates.relabel g331 PureSites.g117 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg117) (by decide)

theorem boundg333 : Universal (edge g333) 10 :=
  LeafCertificates.relabel g333 PureSites.g262 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg262) (by decide)

theorem boundg334 : Universal (edge g334) 4 :=
  LeafCertificates.relabel g334 PureSites.g23 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg23) (by decide)

theorem boundg338 : Universal (edge g338) 8 :=
  LeafCertificates.relabel g338 PureSites.g270 ([7, 3, 4, 5, 6, 0, 1, 2]).get true (by decide) (by decide) (by exact @PureSites.boundg270) (by decide)

theorem boundg341 : Universal (edge g341) 4 :=
  LeafCertificates.relabel g341 PureSites.g235 ([3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg235) (by decide)

theorem boundg340 : Universal (edge g340) 7 :=
  LeafCertificates.relabel g340 PureSites.g2131 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg2131) (by decide)

theorem boundg343 : Universal (edge g343) 6 :=
  LeafCertificates.relabel g343 PureSites.g309 ([3, 5, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg309) (by decide)

theorem boundg345 : Universal (edge g345) 8 :=
  LeafCertificates.relabel g345 PureSites.g1108 ([0, 1, 2, 3, 5, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1108) (by decide)

theorem boundg337 : Universal (edge g337) 8 :=
  LeafCertificates.relabel g337 PureSites.g1152 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg1152) (by decide)

theorem boundg351 : Universal (edge g351) 10 :=
  LeafCertificates.relabel g351 PureSites.g2658 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg2658) (by decide)

theorem boundg357 : Universal (edge g357) 5 :=
  LeafCertificates.relabel g357 PureSites.g131 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg131) (by decide)

theorem boundg362 : Universal (edge g362) 9 :=
  LeafCertificates.relabel g362 PureSites.g968 ([2, 1, 3, 4, 5, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg968) (by decide)

theorem boundg366 : Universal (edge g366) 5 :=
  LeafCertificates.relabel g366 PureSites.g1741 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1741) (by decide)

theorem boundg375 : Universal (edge g375) 12 :=
  LeafCertificates.relabel g375 PureSites.g1104 ([0, 1, 2, 3, 4, 5, 7, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1104) (by decide)

theorem boundg376 : Universal (edge g376) 9 :=
  LeafCertificates.relabel g376 PureSites.g1930 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg1930) (by decide)

theorem boundg382 : Universal (edge g382) 16 :=
  LeafCertificates.relabel g382 PureSites.g1936 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1936) (by decide)

theorem boundg384 : Universal (edge g384) 10 :=
  LeafCertificates.relabel g384 PureSites.g262 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg262) (by decide)

theorem boundg387 : Universal (edge g387) 13 :=
  LeafCertificates.relabel g387 PureSites.g2665 ([1, 0, 3, 4, 5, 6, 2, 7, 8]).get true (by decide) (by decide) (by exact @PureSites.boundg2665) (by decide)

theorem boundg393 : Universal (edge g393) 9 :=
  LeafCertificates.relabel g393 PureSites.g829 ([2, 1, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg829) (by decide)

theorem boundg397 : Universal (edge g397) 11 :=
  LeafCertificates.relabel g397 PureSites.g226 ([0, 1, 2, 3, 4, 5, 7, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg226) (by decide)

theorem boundg398 : Universal (edge g398) 6 :=
  LeafCertificates.relabel g398 PureSites.g11 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg11) (by decide)

theorem boundg399 : Universal (edge g399) 12 :=
  LeafCertificates.relabel g399 PureSites.g259 ([0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg259) (by decide)

theorem boundg402 : Universal (edge g402) 11 :=
  LeafCertificates.relabel g402 PureSites.g466 ([0, 1, 2, 3, 4, 5, 7, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg466) (by decide)

theorem boundg406 : Universal (edge g406) 9 :=
  LeafCertificates.relabel g406 PureSites.g968 ([2, 1, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @PureSites.boundg968) (by decide)

theorem boundg408 : Universal (edge g408) 7 :=
  LeafCertificates.relabel g408 PureSites.g211 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg211) (by decide)

theorem boundg409 : Universal (edge g409) 6 :=
  LeafCertificates.relabel g409 PureSites.g1965 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg1965) (by decide)

theorem boundg413 : Universal (edge g413) 14 :=
  LeafCertificates.relabel g413 PureSites.g894 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg894) (by decide)

theorem boundg420 : Universal (edge g420) 8 :=
  LeafCertificates.relabel g420 PureSites.g2701 ([0, 3, 2, 4, 5, 6, 7, 1]).get false (by decide) (by decide) (by exact @PureSites.boundg2701) (by decide)

theorem boundg421 : Universal (edge g421) 8 :=
  LeafCertificates.relabel g421 PureSites.g1979 ([1, 2, 5, 4, 6, 7, 3, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1979) (by decide)

theorem boundg424 : Universal (edge g424) 14 :=
  LeafCertificates.relabel g424 PureSites.g1210 ([7, 0, 1, 2, 3, 4, 5, 8, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1210) (by decide)

theorem boundg430 : Universal (edge g430) 15 :=
  LeafCertificates.relabel g430 PureSites.g2661 ([2, 1, 0, 4, 5, 6, 7, 3, 8, 9]).get true (by decide) (by decide) (by exact @PureSites.boundg2661) (by decide)

theorem boundg436 : Universal (edge g436) 7 :=
  LeafCertificates.relabel g436 PortBatch.g635 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg635) (by decide)

theorem boundg449 : Universal (edge g449) 8 :=
  LeafCertificates.relabel g449 PureSites.g87 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg87) (by decide)

theorem boundg450 : Universal (edge g450) 4 :=
  LeafCertificates.relabel g450 PureSites.g69 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg69) (by decide)

theorem boundg452 : Universal (edge g452) 5 :=
  LeafCertificates.relabel g452 PureSites.g2319 ([2, 0, 1, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg2319) (by decide)

theorem boundg464 : Universal (edge g464) 8 :=
  LeafCertificates.relabel g464 PureSites.g158 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg158) (by decide)

theorem boundg466 : Universal (edge g466) 14 :=
  LeafCertificates.relabel g466 PureSites.g143 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg143) (by decide)

theorem boundg472 : Universal (edge g472) 8 :=
  LeafCertificates.relabel g472 PureSites.g120 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg120) (by decide)

theorem boundg473 : Universal (edge g473) 12 :=
  LeafCertificates.relabel g473 PureSites.g2071 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg2071) (by decide)

theorem boundg479 : Universal (edge g479) 8 :=
  LeafCertificates.relabel g479 PureSites.g158 ([5, 4, 6, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg158) (by decide)

theorem boundg481 : Universal (edge g481) 14 :=
  LeafCertificates.relabel g481 PureSites.g2098 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2098) (by decide)

theorem boundg496 : Universal (edge g496) 14 :=
  LeafCertificates.relabel g496 PureSites.g2117 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2117) (by decide)

theorem boundg502 : Universal (edge g502) 7 :=
  LeafCertificates.relabel g502 PureSites.g291 ([6, 2, 0, 1, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg291) (by decide)

theorem boundg511 : Universal (edge g511) 8 :=
  LeafCertificates.relabel g511 PureSites.g1960 ([1, 0, 3, 4, 5, 6, 7, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg1960) (by decide)

theorem boundg512 : Universal (edge g512) 8 :=
  LeafCertificates.relabel g512 PureSites.g270 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg270) (by decide)

theorem boundg514 : Universal (edge g514) 16 :=
  LeafCertificates.relabel g514 PureSites.g2354 ([6, 1, 0, 9, 10, 11, 12, 13, 3, 2, 4, 5, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg2354) (by decide)

theorem boundg522 : Universal (edge g522) 8 :=
  LeafCertificates.relabel g522 PureSites.g1960 ([2, 1, 3, 4, 5, 6, 7, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg1960) (by decide)

theorem boundg524 : Universal (edge g524) 5 :=
  LeafCertificates.relabel g524 PureSites.g222 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PureSites.boundg222) (by decide)

theorem boundg528 : Universal (edge g528) 8 :=
  LeafCertificates.relabel g528 PureSites.g324 ([2, 1, 0, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg324) (by decide)

theorem boundg530 : Universal (edge g530) 10 :=
  LeafCertificates.relabel g530 PureSites.g297 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg297) (by decide)

theorem boundg534 : Universal (edge g534) 9 :=
  LeafCertificates.relabel g534 PureSites.g2359 ([5, 0, 1, 2, 6, 7, 8, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg2359) (by decide)

theorem boundg536 : Universal (edge g536) 11 :=
  LeafCertificates.relabel g536 PortBatch.g820 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg820) (by decide)

theorem boundg561 : Universal (edge g561) 8 :=
  LeafCertificates.relabel g561 PureSites.g2195 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PureSites.boundg2195) (by decide)

theorem boundg560 : Universal (edge g560) 10 :=
  LeafCertificates.relabel g560 PureSites.g9 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PureSites.boundg9) (by decide)

theorem boundg563 : Universal (edge g563) 13 :=
  LeafCertificates.relabel g563 PortBatch.g683 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg683) (by decide)

theorem boundg576 : Universal (edge g576) 3 :=
  LeafCertificates.relabel g576 PureSites.g240 ([1, 0, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg240) (by decide)

theorem boundg577 : Universal (edge g577) 4 :=
  LeafCertificates.relabel g577 PureSites.g995 ([0, 1, 3, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg995) (by decide)

theorem boundg579 : Universal (edge g579) 8 :=
  LeafCertificates.relabel g579 PureSites.g1402 ([2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg1402) (by decide)

theorem boundg583 : Universal (edge g583) 10 :=
  LeafCertificates.relabel g583 PureSites.g9 ([5, 2, 1, 0, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg9) (by decide)

theorem boundg584 : Universal (edge g584) 13 :=
  LeafCertificates.relabel g584 PureSites.g2228 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PureSites.boundg2228) (by decide)

theorem boundg591 : Universal (edge g591) 6 :=
  LeafCertificates.relabel g591 PortBatch.g688 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg688) (by decide)

theorem boundg593 : Universal (edge g593) 5 :=
  LeafCertificates.relabel g593 PortBatch.g925 ([4, 1, 0, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg925) (by decide)

theorem boundg594 : Universal (edge g594) 8 :=
  LeafCertificates.relabel g594 PureSites.g780 ([3, 2, 4, 1, 0, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg780) (by decide)

theorem boundg603 : Universal (edge g603) 16 :=
  LeafCertificates.relabel g603 PureSites.g2355 ([1, 2, 0, 5, 6, 7, 8, 9, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg2355) (by decide)

theorem boundg606 : Universal (edge g606) 12 :=
  LeafCertificates.relabel g606 PureSites.g117 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PureSites.boundg117) (by decide)

theorem boundg608 : Universal (edge g608) 14 :=
  LeafCertificates.relabel g608 PortBatch.g691 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg691) (by decide)

theorem boundg639 : Universal (edge g639) 7 :=
  LeafCertificates.relabel g639 PureSites.g211 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg211) (by decide)

theorem boundg640 : Universal (edge g640) 5 :=
  LeafCertificates.relabel g640 PureSites.g56 ([0, 1, 3, 2, 4]).get true (by decide) (by decide) (by exact @PureSites.boundg56) (by decide)

theorem boundg642 : Universal (edge g642) 10 :=
  LeafCertificates.relabel g642 PureSites.g21 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg21) (by decide)

theorem boundg636 : Universal (edge g636) 6 :=
  LeafCertificates.relabel g636 PureSites.g105 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg105) (by decide)

theorem boundg644 : Universal (edge g644) 14 :=
  LeafCertificates.relabel g644 PortBatch.g696 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg696) (by decide)

theorem boundg650 : Universal (edge g650) 9 :=
  LeafCertificates.relabel g650 PureSites.g509 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PureSites.boundg509) (by decide)

theorem boundg669 : Universal (edge g669) 7 :=
  LeafCertificates.relabel g669 PureSites.g164 ([1, 0, 3, 4, 5, 2]).get false (by decide) (by decide) (by exact @PureSites.boundg164) (by decide)

theorem boundg671 : Universal (edge g671) 12 :=
  LeafCertificates.relabel g671 PureSites.g171 ([0, 2, 3, 4, 5, 6, 1]).get true (by decide) (by decide) (by exact @PureSites.boundg171) (by decide)

theorem boundg674 : Universal (edge g674) 14 :=
  LeafCertificates.relabel g674 PortBatch.g700 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg700) (by decide)

theorem boundg679 : Universal (edge g679) 14 :=
  LeafCertificates.relabel g679 PureSites.g1210 ([0, 7, 1, 2, 3, 4, 5, 8, 6]).get true (by decide) (by decide) (by exact @PureSites.boundg1210) (by decide)

theorem boundg682 : Universal (edge g682) 15 :=
  LeafCertificates.relabel g682 PureSites.g2661 ([1, 2, 0, 4, 5, 6, 7, 3, 8, 9]).get true (by decide) (by decide) (by exact @PureSites.boundg2661) (by decide)

theorem boundg696 : Universal (edge g696) 10 :=
  LeafCertificates.relabel g696 PureSites.g2364 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PureSites.boundg2364) (by decide)

theorem boundg700 : Universal (edge g700) 8 :=
  LeafCertificates.relabel g700 PureSites.g5 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @PureSites.boundg5) (by decide)

theorem boundg702 : Universal (edge g702) 13 :=
  LeafCertificates.relabel g702 PureSites.g1770 ([9, 1, 2, 3, 4, 0, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PureSites.boundg1770) (by decide)

theorem boundg721 : Universal (edge g721) 18 :=
  LeafCertificates.relabel g721 PortBatch.g758 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg758) (by decide)

theorem boundg722 : Universal (edge g722) 4 :=
  LeafCertificates.relabel g722 PureSites.g235 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PureSites.boundg235) (by decide)

theorem boundg723 : Universal (edge g723) 5 :=
  LeafCertificates.relabel g723 PureSites.g318 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PureSites.boundg318) (by decide)

theorem boundg724 : Universal (edge g724) 16 :=
  LeafCertificates.relabel g724 PortBatch.g772 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg772) (by decide)

theorem boundg734 : Universal (edge g734) 14 :=
  LeafCertificates.relabel g734 PureSites.g2117 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PureSites.boundg2117) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps

import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg1 : Universal (edge g1) 14 :=
  LeafCertificates.relabel g1 PortBatch.g166 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg166) (by decide)

theorem short028385220v2o (j ext : ℕ) (h : 14+j<14) (_ok : prunedExtra028385220v2o j≤ext) :
    Universal (PendantPivot.Forward (edge g1) roots028385220v2o j) (2*(14+j)+ext) := by
  omega

theorem boundg3 : Universal (edge g3) 14 :=
  LeafCertificates.relabel g3 PortBatch.g133 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg133) (by decide)

theorem short028385221v2o (j ext : ℕ) (h : 14+j<14) (_ok : prunedExtra028385221v2o j≤ext) :
    Universal (PendantPivot.Forward (edge g3) roots028385221v2o j) (2*(14+j)+ext) := by
  omega

theorem boundg5 : Universal (edge g5) 14 :=
  LeafCertificates.relabel g5 PortBatch.g170 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg170) (by decide)

theorem fixed028385228v2on0e0 : Universal (edge g6) 26 :=
  LeafCertificates.relabel g6 PortBatch.g207 ([2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg207) (by decide)

theorem boundg8 : Universal (edge g8) 14 :=
  LeafCertificates.relabel g8 PortBatch.g138 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg138) (by decide)

theorem fixed028385229v2on0e0 : Universal (edge g9) 26 :=
  LeafCertificates.relabel g9 PortBatch.g136 ([2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg136) (by decide)

theorem boundg11 : Universal (edge g11) 16 :=
  LeafCertificates.relabel g11 PortBatch.g274 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg274) (by decide)

def rootfixed028385236v0on0e0 : Rooting (rev (edge g12)) :=
  ⟨3,([1, 2, 3, 3, 2, 2, 2, 1, 0, 8, 9, 9, 9, 9, 8]).get,([3, 2, 1, 0, 2, 2, 2, 3, 4, 5, 6, 6, 6, 6, 5]).get,rfl,by decide,by decide,by decide⟩

theorem boundg14 : Universal (edge g14) 0 :=
  LeafCertificates.relabel g14 PortPilot.g14 ([]).get false (by decide) (by decide) (by exact @PortPilot.boundg14) (by decide)

theorem boundg16 : Universal (edge g16) 9 :=
  LeafCertificates.relabel g16 PortBatch.g114 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg114) (by decide)

theorem boundg17 : Universal (edge g17) 9 :=
  LeafCertificates.relabel g17 PortBatch.g232 ([1, 2, 3, 4, 5, 6, 7, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

theorem boundg22 : Universal (edge g22) 3 :=
  LeafCertificates.relabel g22 PortPilot.g6 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg6) (by decide)

theorem boundg23 : Universal (edge g23) 5 :=
  LeafCertificates.relabel g23 PortBatch.g518 ([1, 0, 4, 3, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

theorem boundg21 : Universal (edge g21) 7 :=
  LeafCertificates.relabel g21 PortPilot.g3 ([0, 4, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg19 : Universal (edge g19) 1 :=
  LeafCertificates.relabel g19 PortPilot.g1 ([0]).get false (by decide) (by decide) (by exact @PortPilot.boundg1) (by decide)

theorem boundg27 : Universal (edge g27) 8 :=
  LeafCertificates.relabel g27 PortBatch.g119 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg119) (by decide)

theorem boundg29 : Universal (edge g29) 6 :=
  LeafCertificates.relabel g29 PortPilot.g40 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg40) (by decide)

theorem boundg36 : Universal (edge g36) 7 :=
  LeafCertificates.relabel g36 PortBatch.g373 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

theorem boundg37 : Universal (edge g37) 4 :=
  LeafCertificates.relabel g37 PortPilot.g36 ([0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg36) (by decide)

theorem boundg39 : Universal (edge g39) 16 :=
  LeafCertificates.relabel g39 PortBatch.g836 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @PortBatch.boundg836) (by decide)

theorem fixed329254970v0in0e0 : Universal (edge g40) 26 :=
  LeafCertificates.relabel g40 PortBatch.g887 ([1, 0, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg887) (by decide)

theorem boundg43 : Universal (edge g43) 12 :=
  LeafCertificates.relabel g43 PortBatch.g837 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg837) (by decide)

theorem boundg44 : Universal (edge g44) 8 :=
  LeafCertificates.relabel g44 PortBatch.g618 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg618) (by decide)

theorem boundg45 : Universal (edge g45) 4 :=
  LeafCertificates.relabel g45 PortBatch.g2 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg2) (by decide)

theorem boundg48 : Universal (edge g48) 8 :=
  LeafCertificates.relabel g48 PortBatch.g84 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg84) (by decide)

theorem boundg49 : Universal (edge g49) 4 :=
  LeafCertificates.relabel g49 PortBatch.g550 ([1, 2, 3, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg550) (by decide)

theorem boundg50 : Universal (edge g50) 5 :=
  LeafCertificates.relabel g50 PortBatch.g358 ([1, 0, 3, 4, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg358) (by decide)

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 PortBatch.g802 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg802) (by decide)

theorem boundg55 : Universal (edge g55) 2 :=
  LeafCertificates.relabel g55 PortPilot.g17 ([0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg17) (by decide)

theorem boundg60 : Universal (edge g60) 10 :=
  LeafCertificates.relabel g60 PortBatch.g298 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem boundg63 : Universal (edge g63) 7 :=
  LeafCertificates.relabel g63 PortPilot.g64 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg66 : Universal (edge g66) 9 :=
  LeafCertificates.relabel g66 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg72 : Universal (edge g72) 12 :=
  LeafCertificates.relabel g72 PortBatch.g507 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg507) (by decide)

def rootfixed028385209v0on0e0 : Rooting (edge g73) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 1, 0, 8, 9, 9, 9, 9, 8]).get,([0, 1, 2, 3, 3, 3, 3, 2, 1, 2, 3, 3, 3, 3, 2]).get,rfl,by decide,by decide,by decide⟩

def rootfixed028385209v0on1e0 : Rooting (edge g74) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 1, 0, 8, 9, 9, 9, 9, 8, 0]).get,([0, 1, 2, 3, 3, 3, 3, 2, 1, 2, 3, 3, 3, 3, 2, 1]).get,rfl,by decide,by decide,by decide⟩

def rootfixed028385209v0on2e0 : Rooting (edge g75) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 1, 0, 8, 9, 9, 9, 9, 8, 0, 0]).get,([0, 1, 2, 3, 3, 3, 3, 2, 1, 2, 3, 3, 3, 3, 2, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def rootfixed028385209v0on3e0 : Rooting (edge g76) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 1, 0, 8, 9, 9, 9, 9, 8, 0, 0, 0]).get,([0, 1, 2, 3, 3, 3, 3, 2, 1, 2, 3, 3, 3, 3, 2, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def rootfixed028385209v0on4e0 : Rooting (edge g77) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 2, 1, 0, 8, 9, 9, 9, 9, 8, 0, 0, 0, 0]).get,([0, 1, 2, 3, 3, 3, 3, 2, 1, 2, 3, 3, 3, 3, 2, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem boundg81 : Universal (edge g81) 6 :=
  LeafCertificates.relabel g81 PortBatch.g508 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg508) (by decide)

def rootfixed029982737v0on0e0 : Rooting (edge g82) :=
  ⟨0,([0, 0, 1, 2, 1, 1, 1, 1, 0, 8, 9, 8, 8, 8, 8]).get,([0, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩

def rootfixed029982737v0on1e0 : Rooting (edge g83) :=
  ⟨0,([0, 0, 1, 2, 1, 1, 1, 1, 0, 8, 9, 8, 8, 8, 8, 0]).get,([0, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2, 1]).get,rfl,by decide,by decide,by decide⟩

def rootfixed029982737v0on2e0 : Rooting (edge g84) :=
  ⟨0,([0, 0, 1, 2, 1, 1, 1, 1, 0, 8, 9, 8, 8, 8, 8, 0, 0]).get,([0, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def rootfixed029982737v0on3e0 : Rooting (edge g85) :=
  ⟨0,([0, 0, 1, 2, 1, 1, 1, 1, 0, 8, 9, 8, 8, 8, 8, 0, 0, 0]).get,([0, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

def rootfixed029982737v0on4e0 : Rooting (edge g86) :=
  ⟨0,([0, 0, 1, 2, 1, 1, 1, 1, 0, 8, 9, 8, 8, 8, 8, 0, 0, 0, 0]).get,([0, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1]).get,rfl,by decide,by decide,by decide⟩

theorem boundg91 : Universal (edge g91) 13 :=
  LeafCertificates.relabel g91 PortBatch.g890 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

theorem boundg98 : Universal (edge g98) 5 :=
  linear g98 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

theorem boundg106 : Universal (edge g106) 6 :=
  LeafCertificates.relabel g106 PortBatch.g640 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg640) (by decide)

theorem boundg111 : Universal (edge g111) 7 :=
  LeafCertificates.relabel g111 PortBatch.g641 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg641) (by decide)

theorem boundg114 : Universal (edge g114) 14 :=
  LeafCertificates.relabel g114 PortBatch.g639 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg639) (by decide)

theorem boundg116 : Universal (edge g116) 8 :=
  linear g116 ([0, 1, 2, 3, 4, 5, 6, 7]).get (by decide) (by decide)

theorem boundg133 : Universal (edge g133) 9 :=
  LeafCertificates.relabel g133 PortBatch.g504 ([2, 6, 1, 0, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

theorem boundg135 : Universal (edge g135) 7 :=
  LeafCertificates.relabel g135 PortBatch.g90 ([1, 0, 3, 4, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg136 : Universal (edge g136) 12 :=
  LeafCertificates.relabel g136 PortBatch.g371 ([1, 0, 7, 8, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg371) (by decide)

theorem boundg139 : Universal (edge g139) 9 :=
  LeafCertificates.relabel g139 PortBatch.g320 ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

theorem boundg142 : Universal (edge g142) 9 :=
  LeafCertificates.relabel g142 PortBatch.g379 ([4, 1, 0, 2, 3, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg379) (by decide)

theorem boundg143 : Universal (edge g143) 6 :=
  LeafCertificates.relabel g143 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

theorem boundg186 : Universal (edge g186) 12 :=
  LeafCertificates.relabel g186 PortBatch.g878 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg878) (by decide)

theorem boundg264 : Universal (edge g264) 9 :=
  LeafCertificates.relabel g264 PortBatch.g704 ([5, 6, 7, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg704) (by decide)

theorem boundg357 : Universal (edge g357) 9 :=
  LeafCertificates.relabel g357 PortBatch.g425 ([5, 0, 2, 1, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg425) (by decide)

theorem boundg361 : Universal (edge g361) 5 :=
  LeafCertificates.relabel g361 PortBatch.g350 ([2, 1, 0, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem boundg382 : Universal (edge g382) 10 :=
  LeafCertificates.relabel g382 PortBatch.g361 ([0, 1, 7, 8, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

theorem boundg453 : Universal (edge g453) 5 :=
  LeafCertificates.relabel g453 PortPilot.g16 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg455 : Universal (edge g455) 7 :=
  LeafCertificates.relabel g455 PortBatch.g635 ([0, 1, 2, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg635) (by decide)

theorem boundg501 : Universal (edge g501) 7 :=
  LeafCertificates.relabel g501 PortBatch.g116 ([0, 5, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg518 : Universal (edge g518) 8 :=
  LeafCertificates.relabel g518 PortBatch.g437 ([1, 2, 4, 5, 0, 3, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg437) (by decide)

theorem boundg520 : Universal (edge g520) 11 :=
  LeafCertificates.relabel g520 PortBatch.g475 ([7, 5, 4, 6, 8, 9, 1, 0, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg475) (by decide)

theorem boundg523 : Universal (edge g523) 4 :=
  LeafCertificates.relabel g523 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

theorem boundg524 : Universal (edge g524) 8 :=
  LeafCertificates.relabel g524 PortBatch.g394 ([0, 1, 2, 5, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg394) (by decide)

theorem boundg534 : Universal (edge g534) 7 :=
  LeafCertificates.relabel g534 PortBatch.g352 ([1, 2, 0, 3, 4, 5]).get true (by decide) (by decide) (by exact @PortBatch.boundg352) (by decide)

theorem boundg558 : Universal (edge g558) 11 :=
  LeafCertificates.relabel g558 PortBatch.g444 ([3, 1, 0, 2, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg444) (by decide)

theorem boundg562 : Universal (edge g562) 9 :=
  LeafCertificates.relabel g562 PortBatch.g367 ([1, 0, 3, 4, 5, 7, 8, 2, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg367) (by decide)

theorem boundg565 : Universal (edge g565) 8 :=
  LeafCertificates.relabel g565 PortBatch.g130 ([1, 0, 2, 3, 4, 6, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

theorem boundg574 : Universal (edge g574) 9 :=
  LeafCertificates.relabel g574 PortBatch.g816 ([1, 0, 7, 8, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg816) (by decide)

theorem boundg611 : Universal (edge g611) 13 :=
  LeafCertificates.relabel g611 PortBatch.g897 ([6, 0, 1, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg897) (by decide)

def rootfixed224216168v1on0e0 : Rooting (rev (edge g612)) :=
  ⟨1,([1, 1, 0, 2, 2, 2, 2, 1, 7, 8, 8, 8, 8, 7]).get,([1, 0, 2, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 2]).get,rfl,by decide,by decide,by decide⟩

theorem boundg620 : Universal (edge g620) 7 :=
  LeafCertificates.relabel g620 PortBatch.g904 ([0, 6, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg904) (by decide)

def rootfixed224216634v1in0e0 : Rooting (rev (edge g622)) :=
  ⟨2,([2, 0, 2, 2, 2, 2, 2, 1, 7, 8, 8, 8, 8, 1]).get,([1, 2, 0, 1, 1, 1, 1, 3, 4, 5, 5, 5, 5, 3]).get,rfl,by decide,by decide,by decide⟩

theorem boundg632 : Universal (edge g632) 8 :=
  LeafCertificates.relabel g632 PortBatch.g300 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg300) (by decide)

theorem boundg637 : Universal (edge g637) 9 :=
  LeafCertificates.relabel g637 PortBatch.g910 ([0, 3, 4, 5, 6, 7, 2, 1, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg910) (by decide)

theorem boundg638 : Universal (edge g638) 5 :=
  LeafCertificates.relabel g638 PortBatch.g314 ([1, 0, 3, 4, 2]).get true (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem boundg642 : Universal (edge g642) 8 :=
  LeafCertificates.relabel g642 PortBatch.g901 ([1, 0, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg901) (by decide)

theorem boundg646 : Universal (edge g646) 5 :=
  LeafCertificates.relabel g646 PortBatch.g393 ([0, 4, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

theorem boundg652 : Universal (edge g652) 8 :=
  LeafCertificates.relabel g652 PortBatch.g810 ([1, 0, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg810) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

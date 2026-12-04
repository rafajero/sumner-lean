import Sumner_PureSitesAll
import Sumner_ShortGapsLayer16x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def full013945478v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,1,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site013945478v1.certified) (by exact @PortBatch.case013945478)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap013945478v1n1 R law room⟩

noncomputable def full013945478v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site013945478v11.certified) (by exact @PortBatch.case013945478)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap013945478v11n1 R law room
    · exact gap013945478v11n2 R law room⟩

noncomputable def full013956359v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,1,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site013956359v1.certified) (by exact @PortBatch.case013956359)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap013956359v1n1 R law room⟩

noncomputable def full013956359v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,11,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site013956359v11.certified) (by exact @PortBatch.case013956359)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap013956359v11n1 R law room⟩

noncomputable def full016043136v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,0,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site016043136v0.certified) (by exact @PortBatch.case016043136)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap016043136v0n1 R law room⟩

noncomputable def full016043136v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,1,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site016043136v1.certified) (by exact @PortBatch.case016043136)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap016043136v1n1 R law room⟩

noncomputable def full016043136v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site016043136v3.certified) (by exact @PortBatch.case016043136)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap016043136v3n1 R law room
    · exact gap016043136v3n2 R law room⟩

noncomputable def full016043139v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,0,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site016043139v0.certified) (by exact @PortBatch.case016043139)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap016043139v0n1 R law room
    · exact gap016043139v0n2 R law room⟩

noncomputable def full016043139v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,1,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site016043139v1.certified) (by exact @PortBatch.case016043139)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap016043139v1n1 R law room⟩

noncomputable def full016043139v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site016043139v3.certified) (by exact @PortBatch.case016043139)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap016043139v3n1 R law room
    · exact gap016043139v3n2 R law room⟩

noncomputable def full025938378v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,1,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site025938378v1.certified) (by exact @PortBatch.case025938378)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap025938378v1n1 R law room
    · exact gap025938378v1n2 R law room⟩

noncomputable def full025938378v6 : LeafCertificates.CompleteSite :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,6,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site025938378v6.certified) (by exact @PortBatch.case025938378)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap025938378v6n1 R law room
    · exact gap025938378v6n2 R law room⟩

noncomputable def full025938378v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site025938378v11.certified) (by exact @PortBatch.case025938378)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap025938378v11n1 R law room
    · exact gap025938378v11n2 R law room⟩

noncomputable def full117865175v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,1,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site117865175v1.certified) (by exact @PortBatch.case117865175)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap117865175v1n1 R law room⟩

noncomputable def full117865175v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site117865175v3.certified) (by exact @PortBatch.case117865175)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap117865175v3n1 R law room
    · exact gap117865175v3n2 R law room⟩

noncomputable def full124415525v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,1,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site124415525v1.certified) (by exact @PortBatch.case124415525)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap124415525v1n1 R law room
    · exact gap124415525v1n2 R law room⟩

noncomputable def full124415525v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,11,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site124415525v11.certified) (by exact @PortBatch.case124415525)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap124415525v11n1 R law room⟩

noncomputable def full124415537v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,1,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site124415537v1.certified) (by exact @PortBatch.case124415537)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap124415537v1n1 R law room
    · exact gap124415537v1n2 R law room⟩

noncomputable def full124415537v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,11,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site124415537v11.certified) (by exact @PortBatch.case124415537)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap124415537v11n1 R law room⟩

noncomputable def full124415561v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site124415561v2.certified) (by exact @PortBatch.case124415561)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap124415561v2n1 R law room
    · exact gap124415561v2n2 R law room⟩

noncomputable def full125393888v6 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,6,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393888v6.certified) (by exact @PortBatch.case125393888)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393888v6n1 R law room
    · exact gap125393888v6n2 R law room⟩

noncomputable def full125393888v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393888v11.certified) (by exact @PortBatch.case125393888)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393888v11n1 R law room
    · exact gap125393888v11n2 R law room⟩

noncomputable def full125393889v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,7,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393889v7.certified) (by exact @PortBatch.case125393889)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393889v7n1 R law room
    · exact gap125393889v7n2 R law room⟩

noncomputable def full125393889v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393889v11.certified) (by exact @PortBatch.case125393889)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393889v11n1 R law room
    · exact gap125393889v11n2 R law room⟩

noncomputable def full125393898v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,2,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393898v2.certified) (by exact @PortBatch.case125393898)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393898v2n1 R law room
    · exact gap125393898v2n2 R law room⟩

noncomputable def full125393898v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,7,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393898v7.certified) (by exact @PortBatch.case125393898)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393898v7n1 R law room
    · exact gap125393898v7n2 R law room⟩

noncomputable def full125393898v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,12,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125393898v12.certified) (by exact @PortBatch.case125393898)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125393898v12n1 R law room
    · exact gap125393898v12n2 R law room⟩

noncomputable def full125394024v6 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,6,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125394024v6.certified) (by exact @PortBatch.case125394024)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125394024v6n1 R law room
    · exact gap125394024v6n2 R law room⟩

noncomputable def full125394024v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125394024v11.certified) (by exact @PortBatch.case125394024)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125394024v11n1 R law room
    · exact gap125394024v11n2 R law room⟩

noncomputable def full125394025v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,7,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125394025v7.certified) (by exact @PortBatch.case125394025)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125394025v7n1 R law room
    · exact gap125394025v7n2 R law room⟩

noncomputable def full125394025v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125394025v11.certified) (by exact @PortBatch.case125394025)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125394025v11n1 R law room
    · exact gap125394025v11n2 R law room⟩

noncomputable def full125394034v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,7,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125394034v7.certified) (by exact @PortBatch.case125394034)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125394034v7n1 R law room
    · exact gap125394034v7n2 R law room⟩

noncomputable def full125394034v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,12,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125394034v12.certified) (by exact @PortBatch.case125394034)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125394034v12n1 R law room
    · exact gap125394034v12n2 R law room⟩

noncomputable def full125394296v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,7,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125394296v7.certified) (by exact @PortBatch.case125394296)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125394296v7n1 R law room⟩

noncomputable def full125394296v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,12,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125394296v12.certified) (by exact @PortBatch.case125394296)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125394296v12n1 R law room⟩

noncomputable def full125394297v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,7,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125394297v7.certified) (by exact @PortBatch.case125394297)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125394297v7n1 R law room⟩

noncomputable def full125394297v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,12,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125394297v12.certified) (by exact @PortBatch.case125394297)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125394297v12n1 R law room⟩

noncomputable def full125394306v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,7,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125394306v7.certified) (by exact @PortBatch.case125394306)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125394306v7n1 R law room⟩

noncomputable def full125394306v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,12,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125394306v12.certified) (by exact @PortBatch.case125394306)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125394306v12n1 R law room⟩

noncomputable def full125432633v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,1,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125432633v1.certified) (by exact @PortBatch.case125432633)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125432633v1n1 R law room
    · exact gap125432633v1n2 R law room⟩

noncomputable def full125432633v6 : LeafCertificates.CompleteSite :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,6,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site125432633v6.certified) (by exact @PortBatch.case125432633)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap125432633v6n1 R law room
    · exact gap125432633v6n2 R law room⟩

noncomputable def full125432633v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,11,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125432633v11.certified) (by exact @PortBatch.case125432633)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125432633v11n1 R law room⟩

noncomputable def full125432669v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,1,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site125432669v1.certified) (by exact @PortBatch.case125432669)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap125432669v1n1 R law room⟩

noncomputable def full206679362v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,2,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site206679362v2.certified) (by exact @PortBatch.case206679362)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap206679362v2n1 R law room⟩

noncomputable def full206683162v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,0,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site206683162v0.certified) (by exact @PortBatch.case206683162)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap206683162v0n1 R law room
    · exact gap206683162v0n2 R law room⟩

noncomputable def full206683162v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site206683162v2.certified) (by exact @PortBatch.case206683162)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap206683162v2n1 R law room
    · exact gap206683162v2n2 R law room⟩

noncomputable def full206683162v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,7,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site206683162v7.certified) (by exact @PortBatch.case206683162)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap206683162v7n1 R law room⟩

noncomputable def full214468140v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site214468140v12.certified) (by exact @PortBatch.case214468140)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap214468140v12n1 R law room
    · exact gap214468140v12n2 R law room⟩

noncomputable def full215010824v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,2,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215010824v2.certified) (by exact @PortBatch.case215010824)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215010824v2n1 R law room
    · exact gap215010824v2n2 R law room⟩

noncomputable def full215010824v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,3,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215010824v3.certified) (by exact @PortBatch.case215010824)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215010824v3n1 R law room
    · exact gap215010824v3n2 R law room⟩

noncomputable def full215010824v10 : LeafCertificates.CompleteSite :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,10,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215010824v10.certified) (by exact @PortBatch.case215010824)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215010824v10n1 R law room
    · exact gap215010824v10n2 R law room⟩

noncomputable def full215010824v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,11,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site215010824v11.certified) (by exact @PortBatch.case215010824)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap215010824v11n1 R law room⟩

noncomputable def full215011848v10 : LeafCertificates.CompleteSite :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,10,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site215011848v10.certified) (by exact @PortBatch.case215011848)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap215011848v10n1 R law room⟩

noncomputable def full215011848v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,11,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site215011848v11.certified) (by exact @PortBatch.case215011848)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap215011848v11n1 R law room⟩

noncomputable def full215330812v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,0,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site215330812v0.certified) (by exact @PortBatch.case215330812)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap215330812v0n1 R law room⟩

noncomputable def full215330812v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215330812v2.certified) (by exact @PortBatch.case215330812)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215330812v2n1 R law room
    · exact gap215330812v2n2 R law room⟩

noncomputable def full215330812v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215330812v3.certified) (by exact @PortBatch.case215330812)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215330812v3n1 R law room
    · exact gap215330812v3n2 R law room⟩

noncomputable def full215330815v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,0,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215330815v0.certified) (by exact @PortBatch.case215330815)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215330815v0n1 R law room
    · exact gap215330815v0n2 R law room⟩

noncomputable def full215330815v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215330815v2.certified) (by exact @PortBatch.case215330815)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215330815v2n1 R law room
    · exact gap215330815v2n2 R law room⟩

noncomputable def full215330815v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site215330815v3.certified) (by exact @PortBatch.case215330815)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap215330815v3n1 R law room
    · exact gap215330815v3n2 R law room⟩

noncomputable def full224619413v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site224619413v2.certified) (by exact @PortBatch.case224619413)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap224619413v2n1 R law room
    · exact gap224619413v2n2 R law room⟩

noncomputable def full224619416v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site224619416v2.certified) (by exact @PortBatch.case224619416)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap224619416v2n1 R law room
    · exact gap224619416v2n2 R law room⟩

noncomputable def full224681309v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site224681309v2.certified) (by exact @PortBatch.case224681309)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap224681309v2n1 R law room
    · exact gap224681309v2n2 R law room⟩

noncomputable def full224681309v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site224681309v12.certified) (by exact @PortBatch.case224681309)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap224681309v12n1 R law room
    · exact gap224681309v12n2 R law room⟩

noncomputable def full224681313v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,2,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site224681313v2.certified) (by exact @PortBatch.case224681313)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap224681313v2n1 R law room
    · exact gap224681313v2n2 R law room⟩

noncomputable def full224681313v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site224681313v12.certified) (by exact @PortBatch.case224681313)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap224681313v12n1 R law room
    · exact gap224681313v12n2 R law room⟩

noncomputable def full303733016v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,0,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site303733016v0.certified) (by exact @PortBatch.case303733016)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap303733016v0n1 R law room
    · exact gap303733016v0n2 R law room⟩

noncomputable def full303733016v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,1,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site303733016v1.certified) (by exact @PortBatch.case303733016)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap303733016v1n1 R law room⟩

noncomputable def full303733016v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,3,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site303733016v3.certified) (by exact @PortBatch.case303733016)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap303733016v3n1 R law room
    · exact gap303733016v3n2 R law room⟩

noncomputable def full303733016v4 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,4,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site303733016v4.certified) (by exact @PortBatch.case303733016)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap303733016v4n1 R law room
    · exact gap303733016v4n2 R law room⟩

noncomputable def full303733019v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,0,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site303733019v0.certified) (by exact @PortBatch.case303733019)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap303733019v0n1 R law room⟩

noncomputable def full303733019v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,1,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site303733019v1.certified) (by exact @PortBatch.case303733019)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap303733019v1n1 R law room⟩

noncomputable def full303733019v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,3,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site303733019v3.certified) (by exact @PortBatch.case303733019)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap303733019v3n1 R law room
    · exact gap303733019v3n2 R law room⟩

noncomputable def full303733019v4 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,4,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site303733019v4.certified) (by exact @PortBatch.case303733019)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap303733019v4n1 R law room
    · exact gap303733019v4n2 R law room⟩

noncomputable def full313765118v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,1,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site313765118v1.certified) (by exact @PortBatch.case313765118)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap313765118v1n1 R law room⟩

noncomputable def full313765118v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site313765118v3.certified) (by exact @PortBatch.case313765118)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap313765118v3n1 R law room
    · exact gap313765118v3n2 R law room⟩

noncomputable def full313765118v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,7,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site313765118v7.certified) (by exact @PortBatch.case313765118)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap313765118v7n1 R law room
    · exact gap313765118v7n2 R law room⟩

noncomputable def full313765118v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site313765118v11.certified) (by exact @PortBatch.case313765118)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap313765118v11n1 R law room
    · exact gap313765118v11n2 R law room⟩

noncomputable def full313775104v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,1,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site313775104v1.certified) (by exact @PortBatch.case313775104)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap313775104v1n1 R law room⟩

noncomputable def full313775104v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,3,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site313775104v3.certified) (by exact @PortBatch.case313775104)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap313775104v3n1 R law room
    · exact gap313775104v3n2 R law room⟩

noncomputable def full313775104v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,7,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site313775104v7.certified) (by exact @PortBatch.case313775104)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap313775104v7n1 R law room
    · exact gap313775104v7n2 R law room⟩

noncomputable def full313775104v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,11,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site313775104v11.certified) (by exact @PortBatch.case313775104)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap313775104v11n1 R law room⟩

noncomputable def full314065084v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,0,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site314065084v0.certified) (by exact @PortBatch.case314065084)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap314065084v0n1 R law room⟩

noncomputable def full314065084v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,1,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314065084v1.certified) (by exact @PortBatch.case314065084)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314065084v1n1 R law room
    · exact gap314065084v1n2 R law room⟩

noncomputable def full314065084v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,3,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314065084v3.certified) (by exact @PortBatch.case314065084)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314065084v3n1 R law room
    · exact gap314065084v3n2 R law room⟩

noncomputable def full314065084v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,11,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314065084v11.certified) (by exact @PortBatch.case314065084)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314065084v11n1 R law room
    · exact gap314065084v11n2 R law room⟩

noncomputable def full314065084v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314065084v12.certified) (by exact @PortBatch.case314065084)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314065084v12n1 R law room
    · exact gap314065084v12n2 R law room⟩

noncomputable def full314128340v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,0,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site314128340v0.certified) (by exact @PortBatch.case314128340)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap314128340v0n1 R law room⟩

noncomputable def full314128340v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,1,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314128340v1.certified) (by exact @PortBatch.case314128340)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314128340v1n1 R law room
    · exact gap314128340v1n2 R law room⟩

noncomputable def full314128340v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,3,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314128340v3.certified) (by exact @PortBatch.case314128340)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314128340v3n1 R law room
    · exact gap314128340v3n2 R law room⟩

noncomputable def full314128340v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314128340v11.certified) (by exact @PortBatch.case314128340)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314128340v11n1 R law room
    · exact gap314128340v11n2 R law room⟩

noncomputable def full314131412v1 : LeafCertificates.CompleteSite :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,1,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314131412v1.certified) (by exact @PortBatch.case314131412)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314131412v1n1 R law room
    · exact gap314131412v1n2 R law room⟩

noncomputable def full314131412v3 : LeafCertificates.CompleteSite :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,3,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314131412v3.certified) (by exact @PortBatch.case314131412)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314131412v3n1 R law room
    · exact gap314131412v3n2 R law room⟩

noncomputable def full314131412v10 : LeafCertificates.CompleteSite :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,10,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314131412v10.certified) (by exact @PortBatch.case314131412)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314131412v10n1 R law room
    · exact gap314131412v10n2 R law room⟩

noncomputable def full314131412v11 : LeafCertificates.CompleteSite :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,11,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site314131412v11.certified) (by exact @PortBatch.case314131412)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap314131412v11n1 R law room
    · exact gap314131412v11n2 R law room⟩

noncomputable def full318015378v0 : LeafCertificates.CompleteSite :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,0,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site318015378v0.certified) (by exact @PortBatch.case318015378)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap318015378v0n1 R law room
    · exact gap318015378v0n2 R law room⟩

noncomputable def full318015378v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,2,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site318015378v2.certified) (by exact @PortBatch.case318015378)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap318015378v2n1 R law room⟩

noncomputable def full318015378v7 : LeafCertificates.CompleteSite :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,7,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site318015378v7.certified) (by exact @PortBatch.case318015378)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap318015378v7n1 R law room⟩

noncomputable def full320113264v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site320113264v12.certified) (by exact @PortBatch.case320113264)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap320113264v12n1 R law room
    · exact gap320113264v12n2 R law room⟩

noncomputable def full320113268v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site320113268v12.certified) (by exact @PortBatch.case320113268)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap320113268v12n1 R law room
    · exact gap320113268v12n2 R law room⟩

noncomputable def full320113304v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site320113304v12.certified) (by exact @PortBatch.case320113304)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap320113304v12n1 R law room
    · exact gap320113304v12n2 R law room⟩

noncomputable def full320113308v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,12,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site320113308v12.certified) (by exact @PortBatch.case320113308)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap320113308v12n1 R law room
    · exact gap320113308v12n2 R law room⟩

noncomputable def full324186650v13 : LeafCertificates.CompleteSite :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,13,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site324186650v13.certified) (by exact @PortBatch.case324186650)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap324186650v13n1 R law room
    · exact gap324186650v13n2 R law room⟩

noncomputable def full326495930v5 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,5,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site326495930v5.certified) (by exact @PortBatch.case326495930)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap326495930v5n1 R law room
    · exact gap326495930v5n2 R law room⟩

noncomputable def full326495930v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,12,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site326495930v12.certified) (by exact @PortBatch.case326495930)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap326495930v12n1 R law room
    · exact gap326495930v12n2 R law room⟩

noncomputable def full326495956v5 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,5,false,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site326495956v5.certified) (by exact @PortBatch.case326495956)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap326495956v5n1 R law room⟩

noncomputable def full326495956v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,12,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site326495956v12.certified) (by exact @PortBatch.case326495956)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap326495956v12n1 R law room⟩

noncomputable def full326495960v5 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,5,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site326495960v5.certified) (by exact @PortBatch.case326495960)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap326495960v5n1 R law room
    · exact gap326495960v5n2 R law room⟩

noncomputable def full326495960v12 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,12,true,by
    apply LeafCertificates.complete (a:=2) (by exact PureSites.site326495960v12.certified) (by exact @PortBatch.case326495960)
    intro t pos lt V _ R law room
    have cases : t=1 := by omega
    rcases cases with rfl
    · exact gap326495960v12n1 R law room⟩

noncomputable def full327143148v2 : LeafCertificates.CompleteSite :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,2,false,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site327143148v2.certified) (by exact @PortBatch.case327143148)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap327143148v2n1 R law room
    · exact gap327143148v2n2 R law room⟩

noncomputable def full327143148v9 : LeafCertificates.CompleteSite :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,9,true,by
    apply LeafCertificates.complete (a:=3) (by exact PureSites.site327143148v9.certified) (by exact @PortBatch.case327143148)
    intro t pos lt V _ R law room
    have cases : t=1 ∨ t=2 := by omega
    rcases cases with rfl|rfl
    · exact gap327143148v9n1 R law room
    · exact gap327143148v9n2 R law room⟩

noncomputable def closed : List LeafCertificates.CompleteSite :=
  [full013945478v1, full013945478v11, full013956359v1, full013956359v11, full016043136v0, full016043136v1, full016043136v3, full016043139v0, full016043139v1, full016043139v3, full025938378v1, full025938378v6, full025938378v11, full117865175v1, full117865175v3, full124415525v1, full124415525v11, full124415537v1, full124415537v11, full124415561v2, full125393888v6, full125393888v11, full125393889v7, full125393889v11, full125393898v2, full125393898v7, full125393898v12, full125394024v6, full125394024v11, full125394025v7, full125394025v11, full125394034v7, full125394034v12, full125394296v7, full125394296v12, full125394297v7, full125394297v12, full125394306v7, full125394306v12, full125432633v1, full125432633v6, full125432633v11, full125432669v1, full206679362v2, full206683162v0, full206683162v2, full206683162v7, full214468140v12, full215010824v2, full215010824v3, full215010824v10, full215010824v11, full215011848v10, full215011848v11, full215330812v0, full215330812v2, full215330812v3, full215330815v0, full215330815v2, full215330815v3, full224619413v2, full224619416v2, full224681309v2, full224681309v12, full224681313v2, full224681313v12, full303733016v0, full303733016v1, full303733016v3, full303733016v4, full303733019v0, full303733019v1, full303733019v3, full303733019v4, full313765118v1, full313765118v3, full313765118v7, full313765118v11, full313775104v1, full313775104v3, full313775104v7, full313775104v11, full314065084v0, full314065084v1, full314065084v3, full314065084v11, full314065084v12, full314128340v0, full314128340v1, full314128340v3, full314128340v11, full314131412v1, full314131412v3, full314131412v10, full314131412v11, full318015378v0, full318015378v2, full318015378v7, full320113264v12, full320113268v12, full320113304v12, full320113308v12, full324186650v13, full326495930v5, full326495930v12, full326495956v5, full326495956v12, full326495960v5, full326495960v12, full327143148v2, full327143148v9]

theorem all_counts (i : Fin 111) (t : ℕ) : Universal (LeafTransfer.Add (edge (closed.get i).G) (closed.get i).pivot (closed.get i).outgoing t) (30+2*t) := by intro V _ R ht room; exact (closed.get i).certified t (Nat.zero_le t) R ht room

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps

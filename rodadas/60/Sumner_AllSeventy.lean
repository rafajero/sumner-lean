import Sumner_LastMixedCounts
import Sumner_PureSitesAll

namespace SumnerLocal.ThreeArmBounds.Pivot.AllSeventy
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def s013945478 : LeafCertificates.CompleteSite :=
  ⟨"c16-013945478",PortBatch.entry013945478.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case013945478) R law room
    | succ t => exact PureSites.site013945478v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s013956359 : LeafCertificates.CompleteSite :=
  ⟨"c16-013956359",PortBatch.entry013956359.tree,2,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case013956359) R law room
    | succ t => exact PureSites.site013956359v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s016043136 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case016043136) R law room
    | succ t => exact PureSites.site016043136v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s016043139 : LeafCertificates.CompleteSite :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case016043139) R law room
    | succ t => exact PureSites.site016043139v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s025938378 : LeafCertificates.CompleteSite :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case025938378) R law room
    | succ t => exact PureSites.site025938378v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028385210 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,2,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case028385210) R law room
    | succ t => exact PureSites.site028385210v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028385211 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,2,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case028385211) R law room
    | succ t => exact PureSites.site028385211v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028385212 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385212",PortBatch.entry028385212.tree,2,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case028385212) R law room
    | succ t => exact PureSites.site028385212v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028385220 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385220",PortBatch.entry028385220.tree,2,true,by
    intro t _ V _ R law room
    exact CatalogMixed.m028385220v2Out.sumner t (by change t=0 ∨ 0≤t; omega) R law room⟩

noncomputable def s028385221 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385221",PortBatch.entry028385221.tree,2,true,by
    intro t _ V _ R law room
    exact CatalogMixed.m028385221v2Out.sumner t (by change t=0 ∨ 0≤t; omega) R law room⟩

noncomputable def s028385228 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,2,true,by
    intro t _ V _ R law room
    exact CatalogMixed.m028385228v2Out.sumner t (by change t=0 ∨ 1≤t; omega) R law room⟩

noncomputable def s028385229 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,2,true,by
    intro t _ V _ R law room
    exact CatalogMixed.m028385229v2Out.sumner t (by change t=0 ∨ 1≤t; omega) R law room⟩

noncomputable def s028385236 : LeafCertificates.CompleteSite :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,0,true,by
    intro t _ V _ R law room
    by_cases large : t=0 ∨ 2≤t
    · exact CatalogMixed.m028385236v0Out.sumner t (by exact large) R law room
    · have cases : t=1 := by omega
      rcases cases with rfl
      · exact short028385236n1 R law room⟩

noncomputable def s028387620 : LeafCertificates.CompleteSite :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,8,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case028387620) R law room
    | succ t => exact PureSites.site028387620v8.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028387621 : LeafCertificates.CompleteSite :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,8,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case028387621) R law room
    | succ t => exact PureSites.site028387621v8.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028387622 : LeafCertificates.CompleteSite :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,8,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case028387622) R law room
    | succ t => exact PureSites.site028387622v8.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028388366 : LeafCertificates.CompleteSite :=
  ⟨"c16-028388366",PortBatch.entry028388366.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028388366) R law room
    | succ t => exact PureSites.site028388366v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028388367 : LeafCertificates.CompleteSite :=
  ⟨"c16-028388367",PortBatch.entry028388367.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028388367) R law room
    | succ t => exact PureSites.site028388367v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s028388368 : LeafCertificates.CompleteSite :=
  ⟨"c16-028388368",PortBatch.entry028388368.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case028388368) R law room
    | succ t => exact PureSites.site028388368v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s117865175 : LeafCertificates.CompleteSite :=
  ⟨"c16-117865175",PortBatch.entry117865175.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case117865175) R law room
    | succ t => exact PureSites.site117865175v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s124415525 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415525",PortBatch.entry124415525.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case124415525) R law room
    | succ t => exact PureSites.site124415525v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s124415537 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415537",PortBatch.entry124415537.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case124415537) R law room
    | succ t => exact PureSites.site124415537v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s124415561 : LeafCertificates.CompleteSite :=
  ⟨"c16-124415561",PortBatch.entry124415561.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case124415561) R law room
    | succ t => exact PureSites.site124415561v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125393888 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393888",PortBatch.entry125393888.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125393888) R law room
    | succ t => exact PureSites.site125393888v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125393889 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393889",PortBatch.entry125393889.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125393889) R law room
    | succ t => exact PureSites.site125393889v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125393898 : LeafCertificates.CompleteSite :=
  ⟨"c16-125393898",PortBatch.entry125393898.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125393898) R law room
    | succ t => exact PureSites.site125393898v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125394024 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394024",PortBatch.entry125394024.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125394024) R law room
    | succ t => exact PureSites.site125394024v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125394025 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394025",PortBatch.entry125394025.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125394025) R law room
    | succ t => exact PureSites.site125394025v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125394034 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394034",PortBatch.entry125394034.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125394034) R law room
    | succ t => exact PureSites.site125394034v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125394296 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394296",PortBatch.entry125394296.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125394296) R law room
    | succ t => exact PureSites.site125394296v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125394297 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394297",PortBatch.entry125394297.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125394297) R law room
    | succ t => exact PureSites.site125394297v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125394306 : LeafCertificates.CompleteSite :=
  ⟨"c16-125394306",PortBatch.entry125394306.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125394306) R law room
    | succ t => exact PureSites.site125394306v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125432633 : LeafCertificates.CompleteSite :=
  ⟨"c16-125432633",PortBatch.entry125432633.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125432633) R law room
    | succ t => exact PureSites.site125432633v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s125432669 : LeafCertificates.CompleteSite :=
  ⟨"c16-125432669",PortBatch.entry125432669.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case125432669) R law room
    | succ t => exact PureSites.site125432669v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s206679362 : LeafCertificates.CompleteSite :=
  ⟨"c16-206679362",PortBatch.entry206679362.tree,1,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case206679362) R law room
    | succ t => exact PureSites.site206679362v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s206683162 : LeafCertificates.CompleteSite :=
  ⟨"c16-206683162",PortBatch.entry206683162.tree,1,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case206683162) R law room
    | succ t => exact PureSites.site206683162v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s214468140 : LeafCertificates.CompleteSite :=
  ⟨"c16-214468140",PortBatch.entry214468140.tree,1,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case214468140) R law room
    | succ t => exact PureSites.site214468140v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s215010824 : LeafCertificates.CompleteSite :=
  ⟨"c16-215010824",PortBatch.entry215010824.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case215010824) R law room
    | succ t => exact PureSites.site215010824v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s215011848 : LeafCertificates.CompleteSite :=
  ⟨"c16-215011848",PortBatch.entry215011848.tree,1,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case215011848) R law room
    | succ t => exact PureSites.site215011848v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s215330812 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,1,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case215330812) R law room
    | succ t => exact PureSites.site215330812v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s215330815 : LeafCertificates.CompleteSite :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,1,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case215330815) R law room
    | succ t => exact PureSites.site215330815v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s224619413 : LeafCertificates.CompleteSite :=
  ⟨"c16-224619413",PortBatch.entry224619413.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case224619413) R law room
    | succ t => exact PureSites.site224619413v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s224619416 : LeafCertificates.CompleteSite :=
  ⟨"c16-224619416",PortBatch.entry224619416.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case224619416) R law room
    | succ t => exact PureSites.site224619416v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s224681309 : LeafCertificates.CompleteSite :=
  ⟨"c16-224681309",PortBatch.entry224681309.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case224681309) R law room
    | succ t => exact PureSites.site224681309v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s224681313 : LeafCertificates.CompleteSite :=
  ⟨"c16-224681313",PortBatch.entry224681313.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case224681313) R law room
    | succ t => exact PureSites.site224681313v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s303733016 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733016",PortBatch.entry303733016.tree,8,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case303733016) R law room
    | succ t => exact PureSites.site303733016v8.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s303733019 : LeafCertificates.CompleteSite :=
  ⟨"c16-303733019",PortBatch.entry303733019.tree,8,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 8 true (by exact @PortBatch.case303733019) R law room
    | succ t => exact PureSites.site303733019v8.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s313765118 : LeafCertificates.CompleteSite :=
  ⟨"c16-313765118",PortBatch.entry313765118.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case313765118) R law room
    | succ t => exact PureSites.site313765118v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s313775104 : LeafCertificates.CompleteSite :=
  ⟨"c16-313775104",PortBatch.entry313775104.tree,2,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case313775104) R law room
    | succ t => exact PureSites.site313775104v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s314065084 : LeafCertificates.CompleteSite :=
  ⟨"c16-314065084",PortBatch.entry314065084.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case314065084) R law room
    | succ t => exact PureSites.site314065084v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s314128340 : LeafCertificates.CompleteSite :=
  ⟨"c16-314128340",PortBatch.entry314128340.tree,2,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 false (by exact @PortBatch.case314128340) R law room
    | succ t => exact PureSites.site314128340v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s314131412 : LeafCertificates.CompleteSite :=
  ⟨"c16-314131412",PortBatch.entry314131412.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case314131412) R law room
    | succ t => exact PureSites.site314131412v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s314892748 : LeafCertificates.CompleteSite :=
  ⟨"c16-314892748",PortBatch.entry314892748.tree,1,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case314892748) R law room
    | succ t => exact PureSites.site314892748v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s318015378 : LeafCertificates.CompleteSite :=
  ⟨"c16-318015378",PortBatch.entry318015378.tree,1,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 false (by exact @PortBatch.case318015378) R law room
    | succ t => exact PureSites.site318015378v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320019001 : LeafCertificates.CompleteSite :=
  ⟨"c16-320019001",PortBatch.entry320019001.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case320019001) R law room
    | succ t => exact PureSites.site320019001v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320019028 : LeafCertificates.CompleteSite :=
  ⟨"c16-320019028",PortBatch.entry320019028.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case320019028) R law room
    | succ t => exact PureSites.site320019028v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320019029 : LeafCertificates.CompleteSite :=
  ⟨"c16-320019029",PortBatch.entry320019029.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case320019029) R law room
    | succ t => exact PureSites.site320019029v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320113264 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113264",PortBatch.entry320113264.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case320113264) R law room
    | succ t => exact PureSites.site320113264v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320113268 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113268",PortBatch.entry320113268.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case320113268) R law room
    | succ t => exact PureSites.site320113268v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320113304 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113304",PortBatch.entry320113304.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case320113304) R law room
    | succ t => exact PureSites.site320113304v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s320113308 : LeafCertificates.CompleteSite :=
  ⟨"c16-320113308",PortBatch.entry320113308.tree,0,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 true (by exact @PortBatch.case320113308) R law room
    | succ t => exact PureSites.site320113308v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s324186650 : LeafCertificates.CompleteSite :=
  ⟨"c16-324186650",PortBatch.entry324186650.tree,1,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case324186650) R law room
    | succ t => exact PureSites.site324186650v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s326495930 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495930",PortBatch.entry326495930.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case326495930) R law room
    | succ t => exact PureSites.site326495930v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s326495956 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495956",PortBatch.entry326495956.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case326495956) R law room
    | succ t => exact PureSites.site326495956v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s326495960 : LeafCertificates.CompleteSite :=
  ⟨"c16-326495960",PortBatch.entry326495960.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case326495960) R law room
    | succ t => exact PureSites.site326495960v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s327143148 : LeafCertificates.CompleteSite :=
  ⟨"c16-327143148",PortBatch.entry327143148.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case327143148) R law room
    | succ t => exact PureSites.site327143148v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s329254634 : LeafCertificates.CompleteSite :=
  ⟨"c16-329254634",PortBatch.entry329254634.tree,1,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 1 true (by exact @PortBatch.case329254634) R law room
    | succ t => exact PureSites.site329254634v1.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s329254946 : LeafCertificates.CompleteSite :=
  ⟨"c16-329254946",PortBatch.entry329254946.tree,0,false,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 0 false (by exact @PortBatch.case329254946) R law room
    | succ t => exact PureSites.site329254946v0.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def s329254970 : LeafCertificates.CompleteSite :=
  ⟨"c16-329254970",PortBatch.entry329254970.tree,0,false,by
    intro t _ V _ R law room
    by_cases large : t=0 ∨ 3≤t
    · exact CatalogMixed.m329254970v0In.sumner t (by exact large) R law room
    · have cases : t=1 ∨ t=2 := by omega
      rcases cases with rfl|rfl
      · exact short329254970n1 R law room
      · exact short329254970n2 R law room⟩

noncomputable def s329255004 : LeafCertificates.CompleteSite :=
  ⟨"c16-329255004",PortBatch.entry329255004.tree,2,true,by
    intro t _ V _ R law room; cases t with
    | zero => exact LeafCertificates.add_zero 2 true (by exact @PortBatch.case329255004) R law room
    | succ t => exact PureSites.site329255004v2.certified (t+1) (by change 0≤t+1; omega) R law room⟩

noncomputable def covered : List LeafCertificates.CompleteSite := [s013945478, s013956359, s016043136, s016043139, s025938378, s028385210, s028385211, s028385212, s028385220, s028385221, s028385228, s028385229, s028385236, s028387620, s028387621, s028387622, s028388366, s028388367, s028388368, s117865175, s124415525, s124415537, s124415561, s125393888, s125393889, s125393898, s125394024, s125394025, s125394034, s125394296, s125394297, s125394306, s125432633, s125432669, s206679362, s206683162, s214468140, s215010824, s215011848, s215330812, s215330815, s224619413, s224619416, s224681309, s224681313, s303733016, s303733019, s313765118, s313775104, s314065084, s314128340, s314131412, s314892748, s318015378, s320019001, s320019028, s320019029, s320113264, s320113268, s320113304, s320113308, s324186650, s326495930, s326495956, s326495960, s327143148, s329254634, s329254946, s329254970, s329255004]

def sourceIndex (i : Fin 70) : Fin 72 :=
  ⟨if i.val<8 then i.val else if i.val<41 then i.val+1 else i.val+2,by split_ifs <;> omega⟩

theorem source_index_surj (j : Fin 72) (h8 : j.val≠8) (h42 : j.val≠42) :
    ∃ i : Fin 70, sourceIndex i=j := by
  by_cases low : j.val<8
  · refine ⟨⟨j.val,by omega⟩,Fin.ext ?_⟩
    simp [sourceIndex,low]
  by_cases mid : j.val<42
  · refine ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩
    have h1 : ¬ j.val-1<8 := by omega
    have h2 : j.val-1<41 := by omega
    simp only [sourceIndex,if_neg h1,if_pos h2]
    omega
  · refine ⟨⟨j.val-2,by omega⟩,Fin.ext ?_⟩
    have h1 : ¬ j.val-2<8 := by omega
    have h2 : ¬ j.val-2<41 := by omega
    simp only [sourceIndex,if_neg h1,if_neg h2]
    omega

theorem source_agrees : ∀ i : Fin 70,(covered.get i).G=(PortBatch.catalog.get (sourceIndex i)).tree := by decide

/-- Every one of the seventy original labelled seeds has a fixed parent and
direction which work for every leaf count, including the original order. -/
theorem one_site_per_seed (j : Fin 72) (h8 : j.val≠8) (h42 : j.val≠42) :
    ∃ (p : Fin 16) (b : Bool),∀ t,Universal (LeafTransfer.Add (edge (PortBatch.catalog.get j).tree) p b t) (30+2*t) := by
  obtain ⟨i,rfl⟩ := source_index_surj j h8 h42
  refine ⟨(covered.get i).pivot,(covered.get i).outgoing,?_⟩
  intro t V _ R law room
  rw [← source_agrees i]
  exact (covered.get i).certified t (Nat.zero_le t) R law room

end SumnerLocal.ThreeArmBounds.Pivot.AllSeventy

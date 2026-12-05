import Sumner_RootedPairs00
import Sumner_RootedPairs01
import Sumner_RootedPairs02
import Sumner_RootedPairs03
import Sumner_RootedPairs04
import Sumner_MarkedCases

namespace SumnerLocal.ThreeArmBounds.Pivot.RootedPairs
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

structure Entry where
  id : String
  G : Edges 16
  pivot : Fin 16
  root : Fin 16
  outgoing : Bool
  certified : Universal (edge G) 30

noncomputable def site0 : Entry := ⟨"c16-028560317",RootedPairs00.g0,10,1,true,by exact @RootedPairs00.case0⟩

noncomputable def site1 : Entry := ⟨"c16-028560323",RootedPairs00.g9,6,1,true,by exact @RootedPairs00.case1⟩

noncomputable def site2 : Entry := ⟨"c16-028560323",RootedPairs00.g9,10,1,true,by exact @RootedPairs00.case2⟩

noncomputable def site3 : Entry := ⟨"c16-028560334",RootedPairs00.g13,2,1,true,by exact @RootedPairs00.case3⟩

noncomputable def site4 : Entry := ⟨"c16-028560334",RootedPairs00.g13,6,1,true,by exact @RootedPairs00.case4⟩

noncomputable def site5 : Entry := ⟨"c16-028560334",RootedPairs00.g13,10,1,true,by exact @RootedPairs00.case5⟩

noncomputable def site6 : Entry := ⟨"c16-028560456",RootedPairs00.g15,10,1,true,by exact @RootedPairs00.case6⟩

noncomputable def site7 : Entry := ⟨"c16-028560468",RootedPairs00.g18,6,1,true,by exact @RootedPairs00.case7⟩

noncomputable def site8 : Entry := ⟨"c16-028560468",RootedPairs00.g18,10,1,true,by exact @RootedPairs00.case8⟩

noncomputable def site9 : Entry := ⟨"c16-028564411",RootedPairs00.g21,10,1,true,by exact @RootedPairs00.case9⟩

noncomputable def site10 : Entry := ⟨"c16-028564424",RootedPairs00.g27,6,1,true,by exact @RootedPairs00.case10⟩

noncomputable def site11 : Entry := ⟨"c16-028564429",RootedPairs00.g30,6,1,true,by exact @RootedPairs00.case11⟩

noncomputable def site12 : Entry := ⟨"c16-028564429",RootedPairs00.g30,10,1,true,by exact @RootedPairs00.case12⟩

noncomputable def site13 : Entry := ⟨"c16-028564460",RootedPairs00.g34,2,1,true,by exact @RootedPairs00.case13⟩

noncomputable def site14 : Entry := ⟨"c16-028564460",RootedPairs00.g34,6,1,true,by exact @RootedPairs00.case14⟩

noncomputable def site15 : Entry := ⟨"c16-028564465",RootedPairs00.g38,2,1,true,by exact @RootedPairs00.case15⟩

noncomputable def site16 : Entry := ⟨"c16-028564465",RootedPairs01.g0,6,1,true,by exact @RootedPairs01.case16⟩

noncomputable def site17 : Entry := ⟨"c16-028564465",RootedPairs01.g0,10,1,true,by exact @RootedPairs01.case17⟩

noncomputable def site18 : Entry := ⟨"c16-028564922",RootedPairs01.g12,10,1,true,by exact @RootedPairs01.case18⟩

noncomputable def site19 : Entry := ⟨"c16-028564943",RootedPairs01.g19,6,1,true,by exact @RootedPairs01.case19⟩

noncomputable def site20 : Entry := ⟨"c16-028564949",RootedPairs01.g24,6,1,true,by exact @RootedPairs01.case20⟩

noncomputable def site21 : Entry := ⟨"c16-028564949",RootedPairs01.g24,10,1,true,by exact @RootedPairs01.case21⟩

noncomputable def site22 : Entry := ⟨"c16-028564997",RootedPairs01.g30,2,1,true,by exact @RootedPairs01.case22⟩

noncomputable def site23 : Entry := ⟨"c16-028564997",RootedPairs01.g30,6,1,true,by exact @RootedPairs01.case23⟩

noncomputable def site24 : Entry := ⟨"c16-028623797",RootedPairs01.g33,2,1,false,by exact @RootedPairs01.case24⟩

noncomputable def site25 : Entry := ⟨"c16-028623797",RootedPairs01.g33,6,1,false,by exact @RootedPairs01.case25⟩

noncomputable def site26 : Entry := ⟨"c16-028623845",RootedPairs01.g46,2,1,false,by exact @RootedPairs01.case26⟩

noncomputable def site27 : Entry := ⟨"c16-132377373",RootedPairs01.g54,11,0,false,by exact @RootedPairs01.case27⟩

noncomputable def site28 : Entry := ⟨"c16-133574097",RootedPairs01.g68,13,0,true,by exact @RootedPairs01.case28⟩

noncomputable def site29 : Entry := ⟨"c16-133574100",RootedPairs01.g71,13,0,true,by exact @RootedPairs01.case29⟩

noncomputable def site30 : Entry := ⟨"c16-133574109",RootedPairs01.g74,13,0,true,by exact @RootedPairs01.case30⟩

noncomputable def site31 : Entry := ⟨"c16-133574127",RootedPairs01.g77,13,0,true,by exact @RootedPairs01.case31⟩

noncomputable def site32 : Entry := ⟨"c16-133620802",RootedPairs02.g0,12,0,true,by exact @RootedPairs02.case32⟩

noncomputable def site33 : Entry := ⟨"c16-133620806",RootedPairs02.g8,12,0,true,by exact @RootedPairs02.case33⟩

noncomputable def site34 : Entry := ⟨"c16-133620818",RootedPairs02.g13,12,0,true,by exact @RootedPairs02.case34⟩

noncomputable def site35 : Entry := ⟨"c16-133620822",RootedPairs02.g18,12,0,true,by exact @RootedPairs02.case35⟩

noncomputable def site36 : Entry := ⟨"c16-133620866",RootedPairs02.g22,12,0,true,by exact @RootedPairs02.case36⟩

noncomputable def site37 : Entry := ⟨"c16-133620870",RootedPairs02.g25,12,0,true,by exact @RootedPairs02.case37⟩

noncomputable def site38 : Entry := ⟨"c16-133639089",RootedPairs02.g28,13,0,true,by exact @RootedPairs02.case38⟩

noncomputable def site39 : Entry := ⟨"c16-133639096",RootedPairs02.g33,9,0,true,by exact @RootedPairs02.case39⟩

noncomputable def site40 : Entry := ⟨"c16-133639098",RootedPairs02.g36,9,0,true,by exact @RootedPairs02.case40⟩

noncomputable def site41 : Entry := ⟨"c16-133639098",RootedPairs02.g36,13,0,true,by exact @RootedPairs02.case41⟩

noncomputable def site42 : Entry := ⟨"c16-133639101",RootedPairs02.g41,13,0,true,by exact @RootedPairs02.case42⟩

noncomputable def site43 : Entry := ⟨"c16-133639108",RootedPairs02.g44,9,0,true,by exact @RootedPairs02.case43⟩

noncomputable def site44 : Entry := ⟨"c16-133639110",RootedPairs02.g47,9,0,true,by exact @RootedPairs02.case44⟩

noncomputable def site45 : Entry := ⟨"c16-133639110",RootedPairs02.g47,13,0,true,by exact @RootedPairs02.case45⟩

noncomputable def site46 : Entry := ⟨"c16-133639137",RootedPairs02.g51,13,0,true,by exact @RootedPairs02.case46⟩

noncomputable def site47 : Entry := ⟨"c16-133639144",RootedPairs02.g54,9,0,true,by exact @RootedPairs02.case47⟩

noncomputable def site48 : Entry := ⟨"c16-133639146",RootedPairs03.g0,9,0,true,by exact @RootedPairs03.case48⟩

noncomputable def site49 : Entry := ⟨"c16-133639146",RootedPairs03.g0,13,0,true,by exact @RootedPairs03.case49⟩

noncomputable def site50 : Entry := ⟨"c16-224298410",RootedPairs03.g12,8,7,false,by exact @RootedPairs03.case50⟩

noncomputable def site51 : Entry := ⟨"c16-224298410",RootedPairs03.g12,12,7,true,by exact @RootedPairs03.case51⟩

noncomputable def site52 : Entry := ⟨"c16-224298422",RootedPairs03.g47,12,7,true,by exact @RootedPairs03.case52⟩

noncomputable def site53 : Entry := ⟨"c16-226568060",RootedPairs03.g50,2,1,true,by exact @RootedPairs03.case53⟩

noncomputable def site54 : Entry := ⟨"c16-226807513",RootedPairs03.g65,13,0,true,by exact @RootedPairs03.case54⟩

noncomputable def site55 : Entry := ⟨"c16-226807520",RootedPairs03.g70,9,0,true,by exact @RootedPairs03.case55⟩

noncomputable def site56 : Entry := ⟨"c16-226807522",RootedPairs03.g75,9,0,true,by exact @RootedPairs03.case56⟩

noncomputable def site57 : Entry := ⟨"c16-226807522",RootedPairs03.g75,13,0,true,by exact @RootedPairs03.case57⟩

noncomputable def site58 : Entry := ⟨"c16-226807538",RootedPairs03.g78,5,0,true,by exact @RootedPairs03.case58⟩

noncomputable def site59 : Entry := ⟨"c16-226807538",RootedPairs03.g78,9,0,true,by exact @RootedPairs03.case59⟩

noncomputable def site60 : Entry := ⟨"c16-226807540",RootedPairs03.g80,5,0,true,by exact @RootedPairs03.case60⟩

noncomputable def site61 : Entry := ⟨"c16-226807540",RootedPairs03.g80,9,0,true,by exact @RootedPairs03.case61⟩

noncomputable def site62 : Entry := ⟨"c16-226807540",RootedPairs03.g80,13,0,true,by exact @RootedPairs03.case62⟩

noncomputable def site63 : Entry := ⟨"c16-226807568",RootedPairs03.g84,1,0,true,by exact @RootedPairs03.case63⟩

noncomputable def site64 : Entry := ⟨"c16-226807568",RootedPairs04.g0,5,0,true,by exact @RootedPairs04.case64⟩

noncomputable def site65 : Entry := ⟨"c16-226807568",RootedPairs04.g0,9,0,true,by exact @RootedPairs04.case65⟩

noncomputable def site66 : Entry := ⟨"c16-327287763",RootedPairs04.g7,12,0,true,by exact @RootedPairs04.case66⟩

noncomputable def site67 : Entry := ⟨"c16-328613536",RootedPairs04.g29,12,0,true,by exact @RootedPairs04.case67⟩

noncomputable def site68 : Entry := ⟨"c16-328613542",RootedPairs04.g35,8,0,true,by exact @RootedPairs04.case68⟩

noncomputable def site69 : Entry := ⟨"c16-328613542",RootedPairs04.g35,12,0,true,by exact @RootedPairs04.case69⟩

noncomputable def site70 : Entry := ⟨"c16-328613546",RootedPairs04.g39,12,0,true,by exact @RootedPairs04.case70⟩

noncomputable def site71 : Entry := ⟨"c16-328613552",RootedPairs04.g43,8,0,true,by exact @RootedPairs04.case71⟩

noncomputable def site72 : Entry := ⟨"c16-328613552",RootedPairs04.g43,12,0,true,by exact @RootedPairs04.case72⟩

noncomputable def site73 : Entry := ⟨"c16-328613576",RootedPairs04.g46,12,0,true,by exact @RootedPairs04.case73⟩

noncomputable def site74 : Entry := ⟨"c16-328613582",RootedPairs04.g49,8,0,true,by exact @RootedPairs04.case74⟩

noncomputable def site75 : Entry := ⟨"c16-328613582",RootedPairs04.g49,12,0,true,by exact @RootedPairs04.case75⟩

noncomputable def site76 : Entry := ⟨"c16-328613586",RootedPairs04.g52,12,0,true,by exact @RootedPairs04.case76⟩

noncomputable def site77 : Entry := ⟨"c16-328613592",RootedPairs04.g55,8,0,true,by exact @RootedPairs04.case77⟩

noncomputable def site78 : Entry := ⟨"c16-328613592",RootedPairs04.g55,12,0,true,by exact @RootedPairs04.case78⟩

noncomputable def catalog : List Entry := [site0, site1, site2, site3, site4, site5, site6, site7, site8, site9, site10, site11, site12, site13, site14, site15, site16, site17, site18, site19, site20, site21, site22, site23, site24, site25, site26, site27, site28, site29, site30, site31, site32, site33, site34, site35, site36, site37, site38, site39, site40, site41, site42, site43, site44, site45, site46, site47, site48, site49, site50, site51, site52, site53, site54, site55, site56, site57, site58, site59, site60, site61, site62, site63, site64, site65, site66, site67, site68, site69, site70, site71, site72, site73, site74, site75, site76, site77, site78]

theorem all_79 (i : Fin 79) : Universal (edge (catalog.get i).G) 30 := (catalog.get i).certified

end SumnerLocal.ThreeArmBounds.Pivot.RootedPairs

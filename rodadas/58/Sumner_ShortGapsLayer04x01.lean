import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01
import Sumner_ShortGapsLayer03x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g4p2 : Rule (edge g4) :=
  labelled_rule g4 g1 g7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

def g4p3 : Rule (edge g4) :=
  labelled_rule g4 g10 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg10) (by exact @boundg1) (by decide) (by decide)

theorem boundg17 : Universal (edge g17) 10 :=
  by_window ([g17p1, g17p3] : List (Rule (edge g17))).get 10 0 5 (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 10 :=
  by_window ([g24p1, g24p3] : List (Rule (edge g24))).get 10 0 5 (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 13 :=
  ScoreSeed.by_scores ([g28p2, g28p3] : List (Rule (edge g28))).get 13 6 6 (by decide) middle1

theorem boundg35 : Universal (edge g35) 12 :=
  by_window ([g35p2, g35p1] : List (Rule (edge g35))).get 12 6 0 (by decide) (by decide)

def g42p2 : Rule (edge g42) :=
  labelled_rule g42 g44 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg44) (by exact @boundg1) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 8 :=
  LeafCertificates.relabel g53 g44 ([7, 0, 2, 3, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @boundg44) (by decide)

def g57p1 : Rule (edge g57) :=
  labelled_rule g57 g1 g59 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @boundg1) (by exact @boundg59) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 12 :=
  by_window ([g65p1, g65p6] : List (Rule (edge g65))).get 12 0 5 (by decide) (by decide)

def g72p2 : Rule (edge g72) :=
  labelled_rule g72 g73 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg73) (by exact @boundg1) (by decide) (by decide)

def g93p4 : Rule (edge g93) :=
  labelled_rule g93 g1 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg94) (by decide) (by decide)

noncomputable def a15 : PortOrder.Rule (edge g99) :=
  PortOrder.labelled g99 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 14 10 0)
    (PortOrder.forests g1 g9 g100 g1) (PortOrder.four_bounds g1 g9 g100 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg100) (by exact @boundg1))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g99.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g100 g1) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 13 :=
  ScoreSeed.by_scores ([g105p1, g105p2] : List (Rule (edge g105))).get 13 6 6 (by decide) middle8

def g113p4 : Rule (edge g113) :=
  labelled_rule g113 g1 g116 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg116) (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 12 :=
  by_window ([g119p2, g119p0] : List (Rule (edge g119))).get 12 0 6 (by decide) (by decide)

def g117p1 : Rule (edge g117) :=
  labelled_rule g117 g1 g121 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg1) (by exact @boundg121) (by decide) (by decide)

noncomputable def a20 : PortOrder.Rule (edge g127) :=
  PortOrder.labelled g127 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g128 g129 g1) (PortOrder.four_bounds g1 g128 g129 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg129) (by exact @boundg1))
    a20roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g127.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g129 g1) p)) (a20roles e.1) (a20roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 11 :=
  PortOrder.by_crossing ([g136p2] : List (Rule (edge g136))).get ([a21] : List (PortOrder.Rule (edge g136))).get 11 5 (by decide) (by decide) (by decide)

noncomputable def a24 : PortOrder.Rule (edge g146) :=
  PortOrder.labelled g146 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g128 g147 g1) (PortOrder.four_bounds g1 g128 g147 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg147) (by exact @boundg1))
    a24roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g146.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g147 g1) p)) (a24roles e.1) (a24roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g158p0 : Rule (edge g158) :=
  labelled_rule g158 g159 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg159) (by exact @boundg1) (by decide) (by decide)

def g158p3 : Rule (edge g158) :=
  labelled_rule g158 g6 g161 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg161) (by decide) (by decide)

theorem boundg164 : Universal (edge g164) 12 :=
  combine_pieces g164 g165 g166 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    8 6 (by exact @boundg165) (by exact @boundg166) (by decide) (by decide)

noncomputable def a28 : PortOrder.Rule (edge g167) :=
  PortOrder.labelled g167 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g128 g168 g1) (PortOrder.four_bounds g1 g128 g168 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg168) (by exact @boundg1))
    a28roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g167.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g168 g1) p)) (a28roles e.1) (a28roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 13 :=
  combine_pieces g174 g89 g175 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 8 (by exact @boundg89) (by exact @boundg175) (by decide) (by decide)

def g183p2 : Rule (edge g183) :=
  labelled_rule g183 g1 g184 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg184) (by decide) (by decide)

def g180p2 : Rule (edge g180) :=
  labelled_rule g180 g23 g186 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 12 (by exact @boundg23) (by exact @boundg186) (by decide) (by decide)

def g188p6 : Rule (edge g188) :=
  labelled_rule g188 g1 g189 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg189) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 19 :=
  combine_pieces g196 g131 g197 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg131) (by exact @boundg197) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 8 :=
  by_window ([g203p0, g203p3] : List (Rule (edge g203))).get 8 0 4 (by decide) (by decide)

noncomputable def a33 : PortOrder.Rule (edge g205) :=
  PortOrder.labelled g205 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g9 g206 g1) (PortOrder.four_bounds g1 g9 g206 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg206) (by exact @boundg1))
    a33roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g205.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g206 g1) p)) (a33roles e.1) (a33roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 8 :=
  LeafCertificates.relabel g210 g165 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg165) (by decide)

theorem boundg212 : Universal (edge g212) 14 :=
  combine_pieces g212 g213 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    9 7 (by exact @boundg213) (by exact @boundg199) (by decide) (by decide)

def g214p6 : Rule (edge g214) :=
  labelled_rule g214 g1 g215 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg215) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 19 :=
  combine_pieces g218 g131 g219 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @boundg131) (by exact @boundg219) (by decide) (by decide)

theorem boundg225 : Universal (edge g225) 13 :=
  combine_pieces g225 g89 g226 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 8 (by exact @boundg89) (by exact @boundg226) (by decide) (by decide)

def g228p0 : Rule (edge g228) :=
  labelled_rule g228 g226 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg226) (by exact @boundg1) (by decide) (by decide)

theorem boundg229 : Universal (edge g229) 7 :=
  LeafCertificates.relabel g229 g7 ([0, 1, 6, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg7) (by decide)

def g241p6 : Rule (edge g241) :=
  labelled_rule g241 g1 g242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg242) (by decide) (by decide)

def g245p0 : Rule (edge g245) :=
  labelled_rule g245 g246 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg246) (by exact @boundg1) (by decide) (by decide)

noncomputable def a41 : PortOrder.Rule (edge g250) :=
  PortOrder.labelled g250 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g1 g9 g251 g1) (PortOrder.four_bounds g1 g9 g251 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg251) (by exact @boundg1))
    a41roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g250.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g251 g1) p)) (a41roles e.1) (a41roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g252p6 : Rule (edge g252) :=
  labelled_rule g252 g1 g253 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg253) (by decide) (by decide)

def g254p0 : Rule (edge g254) :=
  labelled_rule g254 g255 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg255) (by exact @boundg1) (by decide) (by decide)

theorem fixed125394296v7n1 : Universal (edge g256) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge g256))).get ([a43] : List (PortOrder.Rule (edge g256))).get 32 16 (by decide) (by decide) (by decide)

def g258p6 : Rule (edge g258) :=
  labelled_rule g258 g1 g259 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg259) (by decide) (by decide)

noncomputable def a44 : PortOrder.Rule (edge g261) :=
  PortOrder.labelled g261 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g1 g9 g262 g1) (PortOrder.four_bounds g1 g9 g262 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg262) (by exact @boundg1))
    a44roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g261.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g262 g1) p)) (a44roles e.1) (a44roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g264p6 : Rule (edge g264) :=
  labelled_rule g264 g1 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg1) (by exact @boundg265) (by decide) (by decide)

theorem boundg267 : Universal (edge g267) 14 :=
  LeafCertificates.relabel g267 g129 ([0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]).get false (by decide) (by decide) (by exact @boundg129) (by decide)

def g277p4 : Rule (edge g277) :=
  labelled_rule g277 g1 g279 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg279) (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 10 :=
  LeafCertificates.relabel g287 g100 ([0, 1, 2, 5, 4, 3, 7, 6, 8, 9]).get false (by decide) (by decide) (by exact @boundg100) (by decide)

def g286p4 : Rule (edge g286) :=
  labelled_rule g286 g1 g288 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg288) (by decide) (by decide)

noncomputable def a49 : PortOrder.Rule (edge g290) :=
  PortOrder.labelled g290 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g1 g9 g291 g1) (PortOrder.four_bounds g1 g9 g291 g1 (by exact @boundg1) (by exact @boundg9) (by exact @boundg291) (by exact @boundg1))
    a49roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g290.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g9 g291 g1) p)) (a49roles e.1) (a49roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a50 : PortOrder.Rule (edge g293) :=
  PortOrder.labelled g293 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g128 g294 g1) (PortOrder.four_bounds g1 g128 g294 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg294) (by exact @boundg1))
    a50roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g293.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g294 g1) p)) (a50roles e.1) (a50roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a51 : PortOrder.Rule (edge g296) :=
  PortOrder.labelled g296 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests g1 g128 g297 g1) (PortOrder.four_bounds g1 g128 g297 g1 (by exact @boundg1) (by exact @boundg128) (by exact @boundg297) (by exact @boundg1))
    a51roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g296.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g128 g297 g1) p)) (a51roles e.1) (a51roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg304 : Universal (edge g304) 10 :=
  by_window ([g304p0, g304p3] : List (Rule (edge g304))).get 10 5 0 (by decide) (by decide)

theorem boundg314 : Universal (edge g314) 10 :=
  by_window ([g314p0, g314p3] : List (Rule (edge g314))).get 10 5 0 (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 13 :=
  LeafCertificates.relabel g323 g291 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg291) (by decide)

theorem boundg328 : Universal (edge g328) 14 :=
  combine_pieces g328 g213 g326 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 7 (by exact @boundg213) (by exact @boundg326) (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 17 :=
  combine_pieces g330 g331 g332 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 10 (by exact @boundg331) (by exact @boundg332) (by decide) (by decide)

def g342p5 : Rule (edge g342) :=
  labelled_rule g342 g1 g344 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg344) (by decide) (by decide)

theorem boundg349 : Universal (edge g349) 18 :=
  combine_pieces g349 g331 g350 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 11 (by exact @boundg331) (by exact @boundg350) (by decide) (by decide)

def g356p4 : Rule (edge g356) :=
  labelled_rule g356 g1 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg358) (by decide) (by decide)

theorem boundg360 : Universal (edge g360) 17 :=
  combine_pieces g360 g331 g361 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 10 (by exact @boundg331) (by exact @boundg361) (by decide) (by decide)

def g364p2 : Rule (edge g364) :=
  labelled_rule g364 g365 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    8 1 (by exact @boundg365) (by exact @boundg6) (by decide) (by decide)

def g364p0 : Rule (edge g364) :=
  labelled_rule g364 g361 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg361) (by exact @boundg1) (by decide) (by decide)

theorem boundg370 : Universal (edge g370) 11 :=
  by_window ([g370p1] : List (Rule (edge g370))).get 11 4 2 (by decide) (by decide)

def g372p2 : Rule (edge g372) :=
  labelled_rule g372 g365 g23 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg365) (by exact @boundg23) (by decide) (by decide)

def g373p1 : Rule (edge g373) :=
  labelled_rule g373 g374 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg374) (by exact @boundg1) (by decide) (by decide)

theorem boundg381 : Universal (edge g381) 19 :=
  combine_pieces g381 g382 g383 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @boundg382) (by exact @boundg383) (by decide) (by decide)

def g385p1 : Rule (edge g385) :=
  labelled_rule g385 g386 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @boundg386) (by exact @boundg1) (by decide) (by decide)

noncomputable def a59 : PortOrder.Rule (edge g385) :=
  PortOrder.labelled g385 (PortOrder.four 0 10 4 2) (PortOrder.four 0 16 6 2) (PortOrder.four 0 16 16 16)
    (PortOrder.forests g1 g388 g45 g23) (PortOrder.four_bounds g1 g388 g45 g23 (by exact @boundg1) (by exact @boundg388) (by exact @boundg45) (by exact @boundg23))
    a59roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g385.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g388 g45 g23) p)) (a59roles e.1) (a59roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g391p2 : Rule (edge g391) :=
  labelled_rule g391 g6 g392 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg6) (by exact @boundg392) (by decide) (by decide)

def g389p0 : Rule (edge g389) :=
  labelled_rule g389 g1 g394 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg394) (by decide) (by decide)

def g395p1 : Rule (edge g395) :=
  labelled_rule g395 g396 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg396) (by exact @boundg1) (by decide) (by decide)

def g400p1 : Rule (edge g400) :=
  labelled_rule g400 g401 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg401) (by exact @boundg1) (by decide) (by decide)

def g404p0 : Rule (edge g404) :=
  labelled_rule g404 g6 g405 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg6) (by exact @boundg405) (by decide) (by decide)

def g404p5 : Rule (edge g404) :=
  labelled_rule g404 g407 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg407) (by exact @boundg1) (by decide) (by decide)

def g404p3 : Rule (edge g404) :=
  labelled_rule g404 g1 g412 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg1) (by exact @boundg412) (by decide) (by decide)

theorem boundg419 : Universal (edge g419) 15 :=
  ScoreSeed.by_scores ([g419p1, g419p2] : List (Rule (edge g419))).get 15 7 7 (by decide) middle30

noncomputable def a64 : PortOrder.Rule (edge g422) :=
  PortOrder.labelled g422 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g423 g23 g1) (PortOrder.four_bounds g1 g423 g23 g1 (by exact @boundg1) (by exact @boundg423) (by exact @boundg23) (by exact @boundg1))
    a64roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g422.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g423 g23 g1) p)) (a64roles e.1) (a64roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a65 : PortOrder.Rule (edge g428) :=
  PortOrder.labelled g428 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g429 g23 g1) (PortOrder.four_bounds g1 g429 g23 g1 (by exact @boundg1) (by exact @boundg429) (by exact @boundg23) (by exact @boundg1))
    a65roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g428.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g429 g23 g1) p)) (a65roles e.1) (a65roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g435p1 : Rule (edge g435) :=
  labelled_rule g435 g1 g437 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg437) (by decide) (by decide)

def g447p1 : Rule (edge g447) :=
  labelled_rule g447 g1 g448 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg448) (by decide) (by decide)

def g447p2 : Rule (edge g447) :=
  labelled_rule g447 g451 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg451) (by exact @boundg1) (by decide) (by decide)

noncomputable def a70 : PortOrder.Rule (edge g453) :=
  PortOrder.labelled g453 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g454 g23 g1) (PortOrder.four_bounds g1 g454 g23 g1 (by exact @boundg1) (by exact @boundg454) (by exact @boundg23) (by exact @boundg1))
    a70roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g453.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g454 g23 g1) p)) (a70roles e.1) (a70roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a71 : PortOrder.Rule (edge g455) :=
  PortOrder.labelled g455 (PortOrder.four 0 14 2 0) (PortOrder.four 0 16 2 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g456 g23 g1) (PortOrder.four_bounds g1 g456 g23 g1 (by exact @boundg1) (by exact @boundg456) (by exact @boundg23) (by exact @boundg1))
    a71roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g455.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g456 g23 g1) p)) (a71roles e.1) (a71roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a74 : PortOrder.Rule (edge g461) :=
  PortOrder.labelled g461 (PortOrder.four 0 11 3 1) (PortOrder.four 0 14 3 1) (PortOrder.four 0 14 14 15)
    (PortOrder.forests g1 g465 g49 g6) (PortOrder.four_bounds g1 g465 g49 g6 (by exact @boundg1) (by exact @boundg465) (by exact @boundg49) (by exact @boundg6))
    a74roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g461.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g465 g49 g6) p)) (a74roles e.1) (a74roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a75 : PortOrder.Rule (edge g467) :=
  PortOrder.labelled g467 (PortOrder.four 0 11 3 2) (PortOrder.four 0 14 3 2) (PortOrder.four 0 14 14 16)
    (PortOrder.forests g1 g465 g49 g23) (PortOrder.four_bounds g1 g465 g49 g23 (by exact @boundg1) (by exact @boundg465) (by exact @boundg49) (by exact @boundg23))
    a75roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g467.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g465 g49 g23) p)) (a75roles e.1) (a75roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a78 : PortOrder.Rule (edge g477) :=
  PortOrder.labelled g477 (PortOrder.four 0 11 3 1) (PortOrder.four 0 14 3 1) (PortOrder.four 0 14 14 15)
    (PortOrder.forests g1 g480 g49 g6) (PortOrder.four_bounds g1 g480 g49 g6 (by exact @boundg1) (by exact @boundg480) (by exact @boundg49) (by exact @boundg6))
    a78roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g477.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g480 g49 g6) p)) (a78roles e.1) (a78roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a79 : PortOrder.Rule (edge g482) :=
  PortOrder.labelled g482 (PortOrder.four 0 11 3 2) (PortOrder.four 0 14 3 2) (PortOrder.four 0 14 14 16)
    (PortOrder.forests g1 g480 g49 g23) (PortOrder.four_bounds g1 g480 g49 g23 (by exact @boundg1) (by exact @boundg480) (by exact @boundg49) (by exact @boundg23))
    a79roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g482.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g480 g49 g23) p)) (a79roles e.1) (a79roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g486p4 : Rule (edge g486) :=
  labelled_rule g486 g6 g487 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg487) (by decide) (by decide)

def g486p1 : Rule (edge g486) :=
  labelled_rule g486 g1 g488 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg1) (by exact @boundg488) (by decide) (by decide)

def g491p4 : Rule (edge g491) :=
  labelled_rule g491 g23 g487 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg23) (by exact @boundg487) (by decide) (by decide)

noncomputable def a82 : PortOrder.Rule (edge g493) :=
  PortOrder.labelled g493 (PortOrder.four 0 11 3 1) (PortOrder.four 0 14 3 1) (PortOrder.four 0 14 14 15)
    (PortOrder.forests g1 g495 g49 g6) (PortOrder.four_bounds g1 g495 g49 g6 (by exact @boundg1) (by exact @boundg495) (by exact @boundg49) (by exact @boundg6))
    a82roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g493.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g495 g49 g6) p)) (a82roles e.1) (a82roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a83 : PortOrder.Rule (edge g497) :=
  PortOrder.labelled g497 (PortOrder.four 0 11 3 2) (PortOrder.four 0 14 3 2) (PortOrder.four 0 14 14 16)
    (PortOrder.forests g1 g495 g49 g23) (PortOrder.four_bounds g1 g495 g49 g23 (by exact @boundg1) (by exact @boundg495) (by exact @boundg49) (by exact @boundg23))
    a83roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g497.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g495 g49 g23) p)) (a83roles e.1) (a83roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg503 : Universal (edge g503) 10 :=
  LeafCertificates.relabel g503 g59 ([1, 6, 0, 2, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @boundg59) (by decide)

theorem boundg510 : Universal (edge g510) 15 :=
  ScoreSeed.by_scores ([g510p2, g510p3] : List (Rule (edge g510))).get 15 7 7 (by decide) middle34

theorem fixed303733016v0n2 : Universal (edge g513) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge g513))).get ([a87] : List (PortOrder.Rule (edge g513))).get 34 17 (by decide) (by decide) (by decide)

def g521p3 : Rule (edge g521) :=
  labelled_rule g521 g523 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg523) (by exact @boundg1) (by decide) (by decide)

def g527p1 : Rule (edge g527) :=
  labelled_rule g527 g529 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @boundg529) (by exact @boundg1) (by decide) (by decide)

def g533p1 : Rule (edge g533) :=
  labelled_rule g533 g535 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg535) (by exact @boundg1) (by decide) (by decide)

def g559p5 : Rule (edge g559) :=
  labelled_rule g559 g1 g562 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg562) (by decide) (by decide)

def g574p2 : Rule (edge g574) :=
  labelled_rule g574 g575 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg575) (by exact @boundg1) (by decide) (by decide)

def g574p0 : Rule (edge g574) :=
  labelled_rule g574 g1 g578 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg1) (by exact @boundg578) (by decide) (by decide)

theorem boundg592 : Universal (edge g592) 10 :=
  by_window ([g592p1, g592p3] : List (Rule (edge g592))).get 10 5 0 (by decide) (by decide)

noncomputable def a110 : PortOrder.Rule (edge g601) :=
  PortOrder.labelled g601 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g49 g602 g1) (PortOrder.four_bounds g1 g49 g602 g1 (by exact @boundg1) (by exact @boundg49) (by exact @boundg602) (by exact @boundg1))
    a110roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g601.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g49 g602 g1) p)) (a110roles e.1) (a110roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g635p2 : Rule (edge g635) :=
  labelled_rule g635 g1 g638 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg638) (by decide) (by decide)

def g635p3 : Rule (edge g635) :=
  labelled_rule g635 g641 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0)]).get
    10 1 (by exact @boundg641) (by exact @boundg6) (by decide) (by decide)

def g647p2 : Rule (edge g647) :=
  labelled_rule g647 g1 g649 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg1) (by exact @boundg649) (by decide) (by decide)

def g647p3 : Rule (edge g647) :=
  labelled_rule g647 g641 g23 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0), .inr (.inl 1)]).get
    10 2 (by exact @boundg641) (by exact @boundg23) (by decide) (by decide)

def g666p2 : Rule (edge g666) :=
  labelled_rule g666 g1 g668 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg1) (by exact @boundg668) (by decide) (by decide)

def g666p3 : Rule (edge g666) :=
  labelled_rule g666 g670 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    12 1 (by exact @boundg670) (by exact @boundg6) (by decide) (by decide)

noncomputable def a128 : PortOrder.Rule (edge g677) :=
  PortOrder.labelled g677 (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests g1 g678 g49 g1) (PortOrder.four_bounds g1 g678 g49 g1 (by exact @boundg1) (by exact @boundg678) (by exact @boundg49) (by exact @boundg1))
    a128roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g677.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g678 g49 g1) p)) (a128roles e.1) (a128roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a129 : PortOrder.Rule (edge g680) :=
  PortOrder.labelled g680 (PortOrder.four 0 13 3 0) (PortOrder.four 0 15 3 0) (PortOrder.four 0 15 16 0)
    (PortOrder.forests g1 g681 g49 g1) (PortOrder.four_bounds g1 g681 g49 g1 (by exact @boundg1) (by exact @boundg681) (by exact @boundg49) (by exact @boundg1))
    a129roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g680.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g681 g49 g1) p)) (a129roles e.1) (a129roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g698p0 : Rule (edge g698) :=
  labelled_rule g698 g1 g699 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg1) (by exact @boundg699) (by decide) (by decide)

def g698p5 : Rule (edge g698) :=
  labelled_rule g698 g701 g1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg701) (by exact @boundg1) (by decide) (by decide)

def g719p12 : Rule (edge g719) :=
  labelled_rule g719 g1 g720 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg1) (by exact @boundg720) (by decide) (by decide)

def g725p12 : Rule (edge g725) :=
  labelled_rule g725 g1 g726 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg1) (by exact @boundg726) (by decide) (by decide)

def g725p0 : Rule (edge g725) :=
  labelled_rule g725 g727 g724 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 16 (by exact @boundg727) (by exact @boundg724) (by decide) (by decide)

theorem boundg733 : Universal (edge g733) 17 :=
  combine_pieces g733 g734 g735 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 7]).get
    14 9 (by exact @boundg734) (by exact @boundg735) (by decide) (by decide)

noncomputable def a148 : PortOrder.Rule (edge g740) :=
  PortOrder.labelled g740 (PortOrder.four 0 13 2 0) (PortOrder.four 0 15 2 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests g1 g741 g317 g1) (PortOrder.four_bounds g1 g741 g317 g1 (by exact @boundg1) (by exact @boundg741) (by exact @boundg317) (by exact @boundg1))
    a148roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g740.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g741 g317 g1) p)) (a148roles e.1) (a148roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps

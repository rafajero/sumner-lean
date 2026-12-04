import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer02x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer05x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg775 : Universal (edge g775) 11 :=
  combine_pieces g775 g752 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @boundg752) (by exact @boundg19) (by decide) (by decide)

theorem boundg777 : Universal (edge g777) 12 :=
  combine_pieces g777 g778 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    12 2 (by exact @boundg778) (by exact @boundg55) (by decide) (by decide)

def g783p0 : Rule (edge g783) :=
  labelled_rule g783 g14 g784 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg14) (by exact @boundg784) (by decide) (by decide)

theorem boundg785 : Universal (edge g785) 10 :=
  LeafCertificates.relabel g785 g521 ([1, 7, 2, 3, 4, 5, 6, 0]).get true (by decide) (by decide) (by exact @boundg521) (by decide)

theorem boundg792 : Universal (edge g792) 10 :=
  by_window ([g792p1, g792p0] : List (Rule (edge g792))).get 10 0 3 (by decide) (by decide)

theorem boundg797 : Universal (edge g797) 12 :=
  ScoreSeed.by_scores ([g797p0, g797p4, g797p8] : List (Rule (edge g797))).get 12 5 7 (by decide) (PortOrder.turn_middle (D:=edge g797) (E:=edge g798) (by decide) middle54 (by decide))

theorem boundg807 : Universal (edge g807) 11 :=
  LeafCertificates.relabel g807 g668 ([1, 2, 3, 4, 5, 6, 0, 7, 8]).get false (by decide) (by decide) (by exact @boundg668) (by decide)

theorem boundg811 : Universal (edge g811) 9 :=
  LeafCertificates.relabel g811 g456 ([3, 0, 4, 5, 6, 7, 1, 2]).get false (by decide) (by decide) (by exact @boundg456) (by decide)

theorem boundg825 : Universal (edge g825) 11 :=
  combine_pieces g825 g752 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @boundg752) (by exact @boundg22) (by decide) (by decide)

theorem boundg828 : Universal (edge g828) 16 :=
  combine_pieces g828 g660 g829 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6, .inr 7, .inr 8]).get
    11 9 (by exact @boundg660) (by exact @boundg829) (by decide) (by decide)

def g831p0 : Rule (edge g831) :=
  labelled_rule g831 g14 g829 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg829) (by decide) (by decide)

theorem boundg842 : Universal (edge g842) 13 :=
  combine_pieces g842 g843 g844 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6]).get
    9 7 (by exact @boundg843) (by exact @boundg844) (by decide) (by decide)

theorem boundg846 : Universal (edge g846) 12 :=
  combine_pieces g846 g843 g847 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3, .inr 4, .inr 5]).get
    9 6 (by exact @boundg843) (by exact @boundg847) (by decide) (by decide)

def g857p1 : Rule (edge g857) :=
  labelled_rule g857 g858 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg858) (by exact @boundg45) (by decide) (by decide)

def g859p7 : Rule (edge g859) :=
  labelled_rule g859 g860 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8]).get
    11 4 (by exact @boundg860) (by exact @boundg45) (by decide) (by decide)

def g861p1 : Rule (edge g861) :=
  labelled_rule g861 g858 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg858) (by exact @boundg55) (by decide) (by decide)

def g863p1 : Rule (edge g863) :=
  labelled_rule g863 g858 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg858) (by exact @boundg19) (by decide) (by decide)

def g859p1 : Rule (edge g859) :=
  labelled_rule g859 g858 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg858) (by exact @boundg22) (by decide) (by decide)

theorem boundg866 : Universal (edge g866) 15 :=
  combine_pieces g866 g867 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 2 (by exact @boundg867) (by exact @boundg55) (by decide) (by decide)

def g869p0 : Rule (edge g869) :=
  labelled_rule g869 g14 g870 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg14) (by exact @boundg870) (by decide) (by decide)

theorem boundg871 : Universal (edge g871) 13 :=
  combine_pieces g871 g872 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    13 2 (by exact @boundg872) (by exact @boundg55) (by decide) (by decide)

theorem boundg874 : Universal (edge g874) 10 :=
  combine_pieces g874 g687 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @boundg687) (by exact @boundg55) (by decide) (by decide)

theorem boundg877 : Universal (edge g877) 13 :=
  combine_pieces g877 g843 g686 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5]).get
    9 7 (by exact @boundg843) (by exact @boundg686) (by decide) (by decide)

def g881p0 : Rule (edge g881) :=
  labelled_rule g881 g14 g883 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg883) (by decide) (by decide)

def g885p0 : Rule (edge g885) :=
  labelled_rule g885 g14 g887 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg887) (by decide) (by decide)

def g896p0 : Rule (edge g896) :=
  labelled_rule g896 g14 g897 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg14) (by exact @boundg897) (by decide) (by decide)

theorem boundg898 : Universal (edge g898) 12 :=
  combine_pieces g898 g700 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    12 2 (by exact @boundg700) (by exact @boundg55) (by decide) (by decide)

theorem boundg900 : Universal (edge g900) 10 :=
  combine_pieces g900 g719 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    10 2 (by exact @boundg719) (by exact @boundg55) (by decide) (by decide)

theorem boundg902 : Universal (edge g902) 12 :=
  combine_pieces g902 g843 g903 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5]).get
    9 6 (by exact @boundg843) (by exact @boundg903) (by decide) (by decide)

theorem boundg908 : Universal (edge g908) 16 :=
  combine_pieces g908 g660 g710 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6, .inr 7, .inr 8]).get
    11 9 (by exact @boundg660) (by exact @boundg710) (by decide) (by decide)

def g910p0 : Rule (edge g910) :=
  labelled_rule g910 g14 g911 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg14) (by exact @boundg911) (by decide) (by decide)

def g913p0 : Rule (edge g913) :=
  labelled_rule g913 g14 g914 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg14) (by exact @boundg914) (by decide) (by decide)

def g916p0 : Rule (edge g916) :=
  labelled_rule g916 g14 g917 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg14) (by exact @boundg917) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

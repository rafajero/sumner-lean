import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c04f35a1cb2ee217b : Rule (edge cfaee3d3f50457cf6) :=
  labelled_rule cfaee3d3f50457cf6 c23c160a343dda29e c6c2f0f8fdbab302b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @cbab43efa971201d3) (by decide) (by decide)

def c054cd9295888e3bf : Rule (edge ce0e39ea745f2583f) :=
  labelled_rule ce0e39ea745f2583f c23c160a343dda29e cb0aa7ad72a220112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c6464bd309f979600) (by decide) (by decide)

def cd7caf8b729c2aff6 : Rule (edge c962090442a1428b3) :=
  labelled_rule c962090442a1428b3 c3958ed0c7c4c55b8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c73f48c51dc1e7059) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c00d2e7a43bf411b8 : Rule (edge c962090442a1428b3) :=
  labelled_rule c962090442a1428b3 c23c160a343dda29e c33c3500cd4fda069 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @c330bc95f390e778f) (by decide) (by decide)

theorem cb933c67fcf17d9eb : PortOrder.Middle (edge c19bb573589b7f928) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c19bb573589b7f928) c6f4c42ad2995fc58 35 15 20 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (17,12,true,0), (6,1,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c19bb573589b7f928) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ca27bab6cd4e127bf : Rule (edge c79f1ce3d39a5e62d) :=
  labelled_rule c79f1ce3d39a5e62d c610b7f39ce6e06a1 c6c2f0f8fdbab302b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @cbab43efa971201d3) (by decide) (by decide)

theorem c674baba754172e9c : Universal (edge cfad7f7113ba0ecaf) 13 :=
  combine_pieces cfad7f7113ba0ecaf c96c41e37559dd2b6 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @cbc9e560ed3051062) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c93b6dac46f2f8092 : Rule (edge c5e6cca69b8c2ee54) :=
  labelled_rule c5e6cca69b8c2ee54 c610b7f39ce6e06a1 cb0aa7ad72a220112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @c6464bd309f979600) (by decide) (by decide)

theorem c192bd78914bf46fc : PortOrder.Middle (edge cf3fa94f03f661b7a) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf3fa94f03f661b7a) cdf0a28acf3bf3a76 37 16 21 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (18,12,true,0), (6,1,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf3fa94f03f661b7a) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c18e145e54d309f29 : Rule (edge cb26a455bec6d2c9e) :=
  labelled_rule cb26a455bec6d2c9e c8fc51f7eb37c7936 c6c2f0f8fdbab302b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @cbab43efa971201d3) (by decide) (by decide)

theorem c00341dc387ee59ca : PortOrder.Middle (edge ce1d5adcca912e2b0) 39 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce1d5adcca912e2b0) cc675074238b14520 39 16 20 {12}
    [(0,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (20,12,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce1d5adcca912e2b0) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc48f1a54d4892fa5 : Rule (edge c8d33bc78bad603c4) :=
  labelled_rule c8d33bc78bad603c4 c0ac2352b3caf5ecb c6c2f0f8fdbab302b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 10 (by exact @ca55cf2462b51fe6b) (by exact @cbab43efa971201d3) (by decide) (by decide)

theorem cc6faa4dc3fa79a48 : PortOrder.Middle (edge ca666ebf84db14ac6) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca666ebf84db14ac6) c43ca21eb6b2d4785 18 7 9 {7}
    [(0,7,true,0), (8,7,false,0), (9,7,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (10,7,false,0), (6,1,false,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca666ebf84db14ac6) (edge c4781a4657d72e7b6) c43ca21eb6b2d4785 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf695dbad5abb2131 : Universal (edge c3a41aea450541d23) 11 :=
  combine_pieces c3a41aea450541d23 c3fe8da7e15fdf1f0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c558fe602a45220b3) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3b52da141e117cd6 : Rule (edge ca666ebf84db14ac6) :=
  labelled_rule ca666ebf84db14ac6 c333a878e83ea8d96 c214bbd60e575c6b8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c9b48d91e8134eced) (by decide) (by decide)

theorem c88da623ba300254c : PortOrder.Middle (edge c1b2a4d35a592516b) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1b2a4d35a592516b) c18aee2588a81ffb5 15 4 7 {6}
    [(0,6,true,0), (7,6,false,0), (1,0,false,0), (2,1,true,0), (8,6,false,0), (3,2,false,0), (4,2,false,0), (9,6,false,0), (5,1,false,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1b2a4d35a592516b) (edge c4781a4657d72e7b6) c18aee2588a81ffb5 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c847661a2d5e339e0 : Universal (edge c8cc7e74c36be6aa1) 10 :=
  combine_pieces c8cc7e74c36be6aa1 c65e7cadb0bbe655b ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @c1efcd1d7c2819c67) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem cfe84f35763ca2f1e : Universal (edge cf28531532297707b) 11 :=
  combine_pieces cf28531532297707b c3fe8da7e15fdf1f0 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @c558fe602a45220b3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5821d0247ed3b44c : Rule (edge c1b2a4d35a592516b) :=
  labelled_rule c1b2a4d35a592516b c333a878e83ea8d96 cbaa3a73d15b3d9fb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @ce4d2fe54cb92eddb) (by decide) (by decide)

def c44b80aad1d560849 : Rule (edge c1b2a4d35a592516b) :=
  labelled_rule c1b2a4d35a592516b c506505ea77394bb5 c27a4ec0385c36106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @ce52ffe5885599508) (by decide) (by decide)

theorem cc34e2c696dfe2598 : Universal (edge cc126684fe5e4c211) 15 :=
  combine_pieces cc126684fe5e4c211 ccc14f942540ae23b ca282e1e1c9e3dbd2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 9 (by exact @c31869f6022307aad) (by exact @cc5ecbedd8b054a9b) (by decide) (by decide)

theorem c43ecfd69884d1bba : PortOrder.Middle (edge cff61f673b54edcc8) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff61f673b54edcc8) c6f4c42ad2995fc58 35 14 19 {12}
    [(0,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (18,12,false,0), (6,1,false,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff61f673b54edcc8) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cdf69e1245afc873b : Rule (edge cbfc3f1bddae544a2) :=
  labelled_rule cbfc3f1bddae544a2 c23c160a343dda29e c214bbd60e575c6b8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c9b48d91e8134eced) (by decide) (by decide)

def cb831927c29264d45 : Rule (edge cc4729e743d2121b5) :=
  labelled_rule cc4729e743d2121b5 c23c160a343dda29e cbaa3a73d15b3d9fb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @ce4d2fe54cb92eddb) (by decide) (by decide)

theorem cdbaed8a17e28283a : Universal (edge c1ab447ed4b41cec7) 13 :=
  combine_pieces c1ab447ed4b41cec7 c1e9a23e9944f1979 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @cc1895bc35dc55235) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem ca615501701b9580f : Universal (edge c2aaa251819cdd1ea) 15 :=
  combine_pieces c2aaa251819cdd1ea c7ee418bb889beef0 cae44a7f27cdab4cf ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

theorem c4df4579258f89de5 : PortOrder.Middle (edge c2bc6ece51c81baa3) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2bc6ece51c81baa3) cdf0a28acf3bf3a76 37 15 20 {12}
    [(0,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (19,12,false,0), (6,1,false,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2bc6ece51c81baa3) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8345e8576de02332 : Rule (edge cc4ac32fe628d946c) :=
  labelled_rule cc4ac32fe628d946c c610b7f39ce6e06a1 c214bbd60e575c6b8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c9b48d91e8134eced) (by decide) (by decide)

theorem c362684badd92eca7 : Universal (edge c45df3f19d0af8799) 15 :=
  combine_pieces c45df3f19d0af8799 ccc14f942540ae23b c52f71ffa3a6dcd08 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 9 (by exact @c31869f6022307aad) (by exact @cbfca1ddaeeb0cd98) (by decide) (by decide)

theorem ce0c973f1b70b07a6 : PortOrder.Middle (edge c1215f12d7e6237c4) 19 3 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1215f12d7e6237c4) c64453a787e53e74f 19 3 9 {7}
    [(0,7,true,0), (1,0,false,0), (2,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,7,false,0), (6,1,false,0), (11,7,true,0), (12,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1215f12d7e6237c4) (edge c4781a4657d72e7b6) c64453a787e53e74f {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c57e526137b309bdf : Rule (edge c1215f12d7e6237c4) :=
  labelled_rule c1215f12d7e6237c4 c4038fb9b25c265fd c43e6937b63c4323d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c538a0360b9079dfb) (by decide) (by decide)

def ca50987a66bfcad68 : Rule (edge c4379218e37cd0065) :=
  labelled_rule c4379218e37cd0065 c4038fb9b25c265fd cf64d3869f8cdd647 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cf782aaed2339893e) (by decide) (by decide)

theorem s108cap (r t : ℕ) : s108cost r t≤0 := by
  have core : s108coreCost t≤0 := by unfold s108coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s108coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s108cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

noncomputable def cd60adea329eb0c78 : PortOrder.Rule (edge c16f162719eb3ad1d) :=
  PortOrder.labelled c16f162719eb3ad1d (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c14a1c5ab8183947e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c14a1c5ab8183947e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cae128bb9806212ef) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16f162719eb3ad1d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c14a1c5ab8183947e c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s109cap (r t : ℕ) : s109cost r t≤0 := by
  have core : s109coreCost t≤0 := by unfold s109coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s109coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s109cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c673213524d20edd6 : PortOrder.Middle (edge c28edfa89f4fa8573) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c28edfa89f4fa8573) c02926a4146d25537 20 8 11 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c28edfa89f4fa8573) (edge c4781a4657d72e7b6) c02926a4146d25537 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cadeaa5d77fd1bada : Universal (edge cc60b2f5b8d8b9aa1) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cc60b2f5b8d8b9aa1) 24 _ R ht size
  intro U _ R ht size
  exact c1b7cacbf70e645fb.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c5298651d2a01d606 : Universal (edge cef1c0d1c0ec343e5) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cef1c0d1c0ec343e5) 26 _ R ht size
  intro U _ R ht size
  exact c8a82281b63ab5b08.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cdf03d5b1e3a730a1 : Universal (edge cd969ad7c89f13183) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cd969ad7c89f13183) 30 _ R ht size
  intro U _ R ht size
  exact c163be440caa22eec.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cba7aaabe6697f64a : PortOrder.Middle (edge ceae7f201ed30c37e) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ceae7f201ed30c37e) c5d66dd94c552cc51 31 11 16 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (15,12,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ceae7f201ed30c37e) (edge c4781a4657d72e7b6) c5d66dd94c552cc51 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c571e76f43205dc4d : PortOrder.Middle (edge ce7c3942fbf8f9b81) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce7c3942fbf8f9b81) c6b31a1b35ea4735d 33 13 17 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (15,12,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce7c3942fbf8f9b81) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c62177db33be497ab : PortOrder.Middle (edge cc15120d5b04240ae) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc15120d5b04240ae) c18e596bb30af1acf 35 15 18 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (15,12,true,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc15120d5b04240ae) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5e9120d0daaf5590 : PortOrder.Middle (edge c1e8056271f5af428) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1e8056271f5af428) cde678aa0c130794b 37 17 19 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (15,12,true,0), (19,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1e8056271f5af428) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ceaa3a8176fa260b8 : Universal (edge c08b128abb7539481) 14 :=
  LeafCertificates.relabel c08b128abb7539481 c14a1c5ab8183947e ([4, 5, 6, 7, 8, 9, 10, 1, 0, 2, 3, 11, 12]).get false (by decide) (by decide) (by exact @cae128bb9806212ef) (by decide)

theorem s110cap (r t : ℕ) : s110cost r t≤1 := by
  have core : s110coreCost t≤0 := by unfold s110coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s110coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s110cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s111cap (r t : ℕ) : s111cost r t≤1 := by
  have core : s111coreCost t≤0 := by unfold s111coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s111coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s111cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s112cap (r t : ℕ) : s112cost r t≤0 := by
  have core : s112coreCost t≤0 := by unfold s112coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s112coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s112cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem ca1d623c683162928 : PortOrder.Middle (edge cdb030e0d1ea0b2e2) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdb030e0d1ea0b2e2) c02926a4146d25537 20 8 11 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdb030e0d1ea0b2e2) (edge c4781a4657d72e7b6) c02926a4146d25537 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf774cedf07e327c8 : Universal (edge cf00ea6c70dd47459) 12 :=
  combine_pieces cf00ea6c70dd47459 c641e1be9abc0de57 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @ca92a0179c2fbb67e) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c89291fa639d46f7c : Universal (edge c1bffe8f9399f2c9d) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c1bffe8f9399f2c9d) 24 _ R ht size
  intro U _ R ht size
  exact cfc654e6c46f476fe.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ca605f10f297cea99 : Universal (edge c279004feed9e4eda) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c279004feed9e4eda) 26 _ R ht size
  intro U _ R ht size
  exact cba5e7d04d0164b65.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ce20934ccfd414e01 : Universal (edge cd13cf47032ea45a0) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cd13cf47032ea45a0) 30 _ R ht size
  intro U _ R ht size
  exact c59f838d0379f7617.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c5c96d91377dca0bb : PortOrder.Middle (edge c8f502437ea5043b7) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8f502437ea5043b7) c5d66dd94c552cc51 31 11 16 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (15,12,true,0), (10,8,true,0), (7,6,false,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8f502437ea5043b7) (edge c4781a4657d72e7b6) c5d66dd94c552cc51 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce241588d3a7b95ec : Rule (edge cfcbf8117d7bedfbd) :=
  labelled_rule cfcbf8117d7bedfbd c4038fb9b25c265fd c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

def c8d3425717c4b5aed : Rule (edge cfcbf8117d7bedfbd) :=
  labelled_rule cfcbf8117d7bedfbd c1fbf6d32ad0cb882 c4bf2f3ef40ac2607 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 16 (by exact @cb9ea8b28f7e03af2) (by exact @c0e1b88f2793975ff) (by decide) (by decide)

theorem cbaf3d3c980257880 : PortOrder.Middle (edge c75dec62a62079af7) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c75dec62a62079af7) c6b31a1b35ea4735d 33 13 17 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (15,12,true,0), (7,6,false,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c75dec62a62079af7) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb98c8b9ecabff0f5 : Rule (edge c1f681984e603a59a) :=
  labelled_rule c1f681984e603a59a c23c160a343dda29e c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

theorem c3e8c464589f47a22 : PortOrder.Middle (edge cdfdccea90d3d09cc) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdfdccea90d3d09cc) c18e596bb30af1acf 35 15 18 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdfdccea90d3d09cc) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7d766bab25a36732 : Rule (edge cf98c584b900b70e7) :=
  labelled_rule cf98c584b900b70e7 c610b7f39ce6e06a1 c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

theorem c2416ea48dcaa9980 : PortOrder.Middle (edge cfdf1784ec477af60) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfdf1784ec477af60) cde678aa0c130794b 37 17 19 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,false,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (15,12,true,0), (19,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfdf1784ec477af60) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8c3d0689dcfb0794 : Rule (edge c1dcf4545b5c33f4e) :=
  labelled_rule c1dcf4545b5c33f4e c8fc51f7eb37c7936 c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

theorem s113cap (r t : ℕ) : s113cost r t≤1 := by
  have core : s113coreCost t≤0 := by unfold s113coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s113coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s113cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s114cap (r t : ℕ) : s114cost r t≤1 := by
  have core : s114coreCost t≤0 := by unfold s114coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s114coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s114cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s115cap (r t : ℕ) : s115cost r t≤0 := by
  have core : s115coreCost t≤0 := by unfold s115coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s115coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s115cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c30a1d156fd59306a : PortOrder.Middle (edge ce1ed4295ea9c1380) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce1ed4295ea9c1380) cc5719cbd5a3552a8 29 9 15 {8}
    [(0,8,false,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (7,6,true,0), (15,12,true,0), (9,8,true,0), (3,2,false,0), (4,2,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce1ed4295ea9c1380) (edge c4781a4657d72e7b6) cc5719cbd5a3552a8 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf430d97d0704c0cb : PortOrder.Middle (edge c776c43ab44b14f55) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c776c43ab44b14f55) c0dbcb2991b605d0b 22 8 11 {5}
    [(0,5,false,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c776c43ab44b14f55) (edge c4781a4657d72e7b6) c0dbcb2991b605d0b {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c347acf8c785ce7a9 : PortOrder.Middle (edge c8addbd228e72bd57) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8addbd228e72bd57) c5d66dd94c552cc51 31 11 16 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (7,6,true,0), (15,12,true,0), (3,2,false,0), (4,2,false,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8addbd228e72bd57) (edge c4781a4657d72e7b6) c5d66dd94c552cc51 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c446bd5576084c7c2 : PortOrder.Middle (edge c1a7b9348b38fdd03) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1a7b9348b38fdd03) cd26178219da054ab 24 10 12 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (8,5,true,0), (13,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1a7b9348b38fdd03) (edge c4781a4657d72e7b6) cd26178219da054ab {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9be2934e1fdcf14b : Universal (edge cc09fcc0e46d48475) 13 :=
  combine_pieces cc09fcc0e46d48475 c7f26bb9220e70106 cee4e89ea49b3bb5f ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @cbc88c0f551c76ead) (by decide) (by decide)

theorem cc1fe26502fd4720a : PortOrder.Middle (edge c6d5a926eb21c02ad) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6d5a926eb21c02ad) c6b31a1b35ea4735d 33 13 17 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (7,6,true,0), (3,2,false,0), (4,2,false,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6d5a926eb21c02ad) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfeb0c354fa12a4a6 : PortOrder.Middle (edge c15f39fbfd931620e) 26 12 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c15f39fbfd931620e) c3658b7d1b4549b5d 26 12 13 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (13,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (14,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c15f39fbfd931620e) (edge c4781a4657d72e7b6) c3658b7d1b4549b5d {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc2d0f1d47ff5fbd4 : Universal (edge ccfd77760e8e7c808) 14 :=
  combine_pieces ccfd77760e8e7c808 c7517c4eb6b9365ab cee4e89ea49b3bb5f ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @cbc88c0f551c76ead) (by decide) (by decide)

theorem c02a727836427382d : PortOrder.Middle (edge c005f4afa514e7262) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c005f4afa514e7262) c18e596bb30af1acf 35 15 18 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (3,2,false,0), (7,6,true,0), (4,2,false,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c005f4afa514e7262) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c815092ef14e7c06e : PortOrder.Middle (edge c67f45c5271131649) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c67f45c5271131649) c5d66dd94c552cc51 31 11 16 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,false,0), (13,12,true,0), (14,12,true,0), (7,6,true,0), (15,12,true,0), (3,2,false,0), (4,2,false,0), (11,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c67f45c5271131649) (edge c4781a4657d72e7b6) c5d66dd94c552cc51 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c89d97bbd07e86828 : PortOrder.Middle (edge c5d93c805b2ad96fa) 23 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5d93c805b2ad96fa) cfd7632991719029c 23 9 12 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (7,5,true,0), (8,5,true,0), (13,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5d93c805b2ad96fa) (edge c4781a4657d72e7b6) cfd7632991719029c {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1b43e0708a8e791f : Universal (edge c6cbae03e36406caa) 13 :=
  combine_pieces c6cbae03e36406caa cab09b8411fb99fe2 cee4e89ea49b3bb5f ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @cbc88c0f551c76ead) (by decide) (by decide)

theorem c3ec11a4f2a2299f1 : PortOrder.Middle (edge cd97eb8830bffe79c) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd97eb8830bffe79c) ce1818aa41ecf3b9a 33 15 19 {2}
    [(1,2,true,0), (0,1,true,0), (5,0,false,0), (8,0,false,0), (12,0,false,0), (6,5,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (13,12,false,0), (14,12,false,0), (7,6,false,0), (15,12,false,0), (3,2,true,0), (4,2,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd97eb8830bffe79c) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cba41e4a03bd08661 : PortOrder.Middle (edge cd31bc4feacb591e9) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd31bc4feacb591e9) c5f697e3cbf2f31e9 24 10 13 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (8,5,true,0), (14,5,true,0), (13,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd31bc4feacb591e9) (edge c4781a4657d72e7b6) c5f697e3cbf2f31e9 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb1816f3aa0e29a3f : Universal (edge cbb7aa67129b7a745) 14 :=
  combine_pieces cbb7aa67129b7a745 ca282e1e1c9e3dbd2 cee4e89ea49b3bb5f ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @cbc88c0f551c76ead) (by decide) (by decide)

def cb1c11b07d9d9c9a9 : Rule (edge c960e560614157338) :=
  labelled_rule c960e560614157338 c333a878e83ea8d96 c00657bb1da235ff4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cd0e498507b21be68) (by decide) (by decide)

theorem c1c2b69cb6554a05a : PortOrder.Middle (edge c815d6c09dc03e3ff) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c815d6c09dc03e3ff) c2d5a1d065baed4d5 35 16 19 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (8,0,false,0), (12,0,false,0), (6,5,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (18,8,false,0), (13,12,false,0), (14,12,false,0), (7,6,false,0), (15,12,false,0), (4,2,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c815d6c09dc03e3ff) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c56fba9476790ada6 : PortOrder.Middle (edge c7f55f90c3006b335) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7f55f90c3006b335) cea75c52eabf93e53 26 12 14 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (14,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (15,5,true,0), (13,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7f55f90c3006b335) (edge c4781a4657d72e7b6) cea75c52eabf93e53 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem caf11f643612c4631 : Universal (edge c1d91ae1ad4820e3f) 15 :=
  combine_pieces c1d91ae1ad4820e3f c7ee418bb889beef0 cee4e89ea49b3bb5f ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @cbc88c0f551c76ead) (by decide) (by decide)

theorem ccb2bc8eb8d439633 : PortOrder.Middle (edge c31c6db7338dfbf99) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c31c6db7338dfbf99) c5f697e3cbf2f31e9 24 10 13 {5}
    [(0,5,false,0), (13,5,false,0), (14,5,false,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,false,0), (10,9,true,0), (11,9,true,0), (4,3,true,0), (12,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c31c6db7338dfbf99) (edge c4781a4657d72e7b6) c5f697e3cbf2f31e9 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfa3c7cfd9ad6bbad : Universal (edge c72d82de0ad645cd1) 14 :=
  combine_pieces c72d82de0ad645cd1 c52f71ffa3a6dcd08 cee4e89ea49b3bb5f ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @cbc88c0f551c76ead) (by decide) (by decide)

theorem c3aa71041212efde5 : Universal (edge c7f5197e8402f6229) 18 :=
  combine_pieces c7f5197e8402f6229 c6c1f209b13adc736 cf6e31052a120d75e ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @ca222e6b74627f92a) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem s116cap (r t : ℕ) : s116cost r t≤1 := by
  have core : s116coreCost t≤0 := by unfold s116coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s116coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s116cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s117cap (r t : ℕ) : s117cost r t≤1 := by
  have core : s117coreCost t≤0 := by unfold s117coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s117coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s117cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s118cap (r t : ℕ) : s118cost r t≤0 := by
  have core : s118coreCost t≤0 := by unfold s118coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s118coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s118cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c891ed2fc9083dd71 : PortOrder.Middle (edge c9e2d28d2927695a1) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9e2d28d2927695a1) cc5719cbd5a3552a8 29 9 15 {8}
    [(0,8,false,0), (9,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9e2d28d2927695a1) (edge c4781a4657d72e7b6) cc5719cbd5a3552a8 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf5a713ccaa9fba14 : PortOrder.Middle (edge c2e06aacb4c01331b) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2e06aacb4c01331b) c0dbcb2991b605d0b 22 10 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,true,0), (10,9,true,0), (11,9,true,0), (4,3,false,0), (12,9,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2e06aacb4c01331b) (edge c4781a4657d72e7b6) c0dbcb2991b605d0b {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfe777cf09f498937 : Universal (edge c6d480efa11b3ecc6) 10 :=
  combine_pieces c6d480efa11b3ecc6 c39922b1b82fd3bdd cd6b3bea3e63dab15 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @cb0b81ea3972c5fb6) (by decide) (by decide)

def c846cad62c012e752 : Rule (edge c57b7e2882df02eaf) :=
  labelled_rule c57b7e2882df02eaf c333a878e83ea8d96 c4be518ce6c2676cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c4e3e8cfaec9787c5) (by decide) (by decide)

noncomputable def cb240f62f71dc7f1b : PortOrder.Rule (edge c57b7e2882df02eaf) :=
  PortOrder.labelled c57b7e2882df02eaf (PortOrder.four 3 0 6 0) (PortOrder.four 3 0 6 0) (PortOrder.four 9 0 6 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 cd6b3bea3e63dab15 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 cd6b3bea3e63dab15 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @cb0b81ea3972c5fb6) (by exact @c7227043c9b76d235))
    cb0b1853d3d5ab1bb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c57b7e2882df02eaf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 cd6b3bea3e63dab15 c506505ea77394bb5) p)) (cb0b1853d3d5ab1bb e.1) (cb0b1853d3d5ab1bb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c64ad413b843ac628 : Rule (edge c563b6293e9a8703b) :=
  labelled_rule c563b6293e9a8703b c333a878e83ea8d96 c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

theorem cf9dace2bf031709b : PortOrder.Middle (edge c7a094afc25318d41) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7a094afc25318d41) c5d66dd94c552cc51 31 11 16 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7a094afc25318d41) (edge c4781a4657d72e7b6) c5d66dd94c552cc51 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8ab53fa54c986210 : PortOrder.Middle (edge cabedb23f6b5dd3f9) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cabedb23f6b5dd3f9) c6b31a1b35ea4735d 33 13 17 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cabedb23f6b5dd3f9) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c910f1f8759e1f353 : PortOrder.Middle (edge cdf58e140b0ab5cc1) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdf58e140b0ab5cc1) c18e596bb30af1acf 35 15 18 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (1,0,true,0), (5,0,true,0), (12,0,true,0), (2,1,true,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdf58e140b0ab5cc1) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdc11ce1917101de2 : PortOrder.Middle (edge c08edbf73b2c6f117) 31 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c08edbf73b2c6f117) c8f78a10401722df6 31 14 19 {2}
    [(1,2,true,0), (0,1,true,0), (5,0,false,0), (8,0,false,0), (12,0,false,0), (6,5,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (3,2,true,0), (7,6,true,0), (4,2,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c08edbf73b2c6f117) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c37e493c219921cec : PortOrder.Middle (edge c93654278c266bae6) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c93654278c266bae6) cfd7632991719029c 22 10 12 {5}
    [(0,5,false,0), (6,5,true,0), (13,5,false,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,true,0), (10,9,true,0), (4,3,false,0), (11,9,true,0), (12,9,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c93654278c266bae6) (edge c4781a4657d72e7b6) cfd7632991719029c {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c36b2ff9f223baa03 : Universal (edge cf4b195d59ef8615c) 13 :=
  combine_pieces cf4b195d59ef8615c cab09b8411fb99fe2 c1b8797878f9e271b ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @ca5fd04957c74b691) (by decide) (by decide)

theorem cc593a3a1166e534d : PortOrder.Middle (edge c60b8522e4c95e106) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c60b8522e4c95e106) c795ee7a0a01f3038 19 8 9 {3}
    [(0,3,true,0), (11,3,true,0), (4,3,false,0), (5,3,false,0), (1,0,false,0), (2,0,false,0), (7,0,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c60b8522e4c95e106) (edge c4781a4657d72e7b6) c795ee7a0a01f3038 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc7457b0337a7ea59 : Universal (edge c2fe8bdd8220bd3fd) 11 :=
  combine_pieces c2fe8bdd8220bd3fd cab09b8411fb99fe2 cd6b3bea3e63dab15 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4]).get
    7 6 (by exact @c30a81c0e10b8ef08) (by exact @cb0b81ea3972c5fb6) (by decide) (by decide)

def c18656844171d92b5 : Rule (edge c60b8522e4c95e106) :=
  labelled_rule c60b8522e4c95e106 c333a878e83ea8d96 c76a081ff19f086aa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cf4e0e638a089971a) (by decide) (by decide)

theorem cc4ce301e9035adc8 : PortOrder.Middle (edge c19174d069f03833c) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c19174d069f03833c) c8a7cc3cdddf0f9a1 16 7 9 {3}
    [(0,3,false,0), (10,3,false,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c19174d069f03833c) (edge c4781a4657d72e7b6) c8a7cc3cdddf0f9a1 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf079627dc1c6aa76 : Universal (edge c94b55885876a8d00) 10 :=
  combine_pieces c94b55885876a8d00 c39922b1b82fd3bdd c1d3bf4afc1eb090a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @c0d636af7dc855773) (by decide) (by decide)

def c1a7586e84e5b185d : Rule (edge c7f63ee3511c0d05d) :=
  labelled_rule c7f63ee3511c0d05d c318e866e782d32cc c76a081ff19f086aa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @cf4e0e638a089971a) (by decide) (by decide)

def cd8be6e5aea3c7e39 : Rule (edge c7f63ee3511c0d05d) :=
  labelled_rule c7f63ee3511c0d05d c333a878e83ea8d96 c1cf44db3e6b4d9d3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @cdcd52c108bd490ec) (by decide) (by decide)

theorem c288092a5c3a5b866 : Universal (edge ce9c5ed732fb7eea5) 10 :=
  combine_pieces ce9c5ed732fb7eea5 c641e1be9abc0de57 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @ca92a0179c2fbb67e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cd9f00f561f1d8102 : PortOrder.Middle (edge cfe085e63ef0845d1) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfe085e63ef0845d1) ce1818aa41ecf3b9a 33 15 19 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (8,0,false,0), (12,0,false,0), (6,5,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (7,6,true,0), (4,2,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfe085e63ef0845d1) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccb400a9094b38e01 : Rule (edge c0020eff9af64ad37) :=
  labelled_rule c0020eff9af64ad37 c1fbf6d32ad0cb882 ceafdf31222d4dc6b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @cb9ea8b28f7e03af2) (by exact @c8d9217fbedab6f2f) (by decide) (by decide)

def cde88cdda4fd6f3ab : Rule (edge c0020eff9af64ad37) :=
  labelled_rule c0020eff9af64ad37 c506505ea77394bb5 c7989d36c5bb90aec ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @ca8f4a9039a8aec6b) (by decide) (by decide)

theorem c6ab964285426767c : PortOrder.Middle (edge c42c237478548f5f9) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c42c237478548f5f9) c2d5a1d065baed4d5 35 16 19 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (8,0,false,0), (12,0,false,0), (6,5,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (18,8,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (7,6,true,0), (4,2,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c42c237478548f5f9) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb01eac4e74e3a222 : Rule (edge c4407e5197d0b8090) :=
  labelled_rule c4407e5197d0b8090 c23c160a343dda29e c8fc00645ff91fe24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @cad5192428dbb40c2) (by decide) (by decide)

theorem c52be01b0d1e8f844 : PortOrder.Middle (edge cfcb9f7b3f7be78cc) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfcb9f7b3f7be78cc) c0282801cc1274d07 22 10 13 {5}
    [(0,5,false,0), (13,5,false,0), (14,5,false,0), (1,0,true,0), (2,0,true,0), (9,0,true,0), (3,2,true,0), (4,3,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfcb9f7b3f7be78cc) (edge c4781a4657d72e7b6) c0282801cc1274d07 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c17d45d55d15c7f51 : Universal (edge ccc295c0907edb1f0) 14 :=
  combine_pieces ccc295c0907edb1f0 c52f71ffa3a6dcd08 c1b8797878f9e271b ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @ca5fd04957c74b691) (by decide) (by decide)

theorem c71b9ead749a4ec47 : Universal (edge c5cd0f6dacde413cb) 9 :=
  combine_pieces c5cd0f6dacde413cb c7989d36c5bb90aec c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @ca8f4a9039a8aec6b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c6f0fbe721a469100 : Rule (edge cc2fc9418d9a0c3ec) :=
  labelled_rule cc2fc9418d9a0c3ec c1fbf6d32ad0cb882 c5ea2dc64db39e99a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @cb9ea8b28f7e03af2) (by exact @c5164ea1924a31920) (by decide) (by decide)

theorem ce354c6a558196c08 : PortOrder.Middle (edge c5f2f8f9bcdc617e0) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5f2f8f9bcdc617e0) cc14df6eae085cea7 14 6 8 {4}
    [(0,4,false,0), (5,4,true,0), (2,0,true,0), (8,2,false,0), (9,2,false,0), (1,0,true,0), (6,4,true,0), (7,4,true,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5f2f8f9bcdc617e0) (edge c4781a4657d72e7b6) cc14df6eae085cea7 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbc0a08adfdbb71f6 : Universal (edge c0bb3588c92e34cc6) 9 :=
  combine_pieces c0bb3588c92e34cc6 c39922b1b82fd3bdd cbfff363b87756f8b ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @c6c2cd987e5156018) (by decide) (by decide)

theorem c1e187cf11e40ded7 : PortOrder.Middle (edge c3c28d6a26825ec41) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3c28d6a26825ec41) ccf88e0545b2916d2 13 4 6 {1}
    [(0,1,true,0), (7,1,true,0), (8,1,true,0), (3,0,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3c28d6a26825ec41) (edge c4781a4657d72e7b6) ccf88e0545b2916d2 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3447196f9c955944 : Rule (edge c3c28d6a26825ec41) :=
  labelled_rule c3c28d6a26825ec41 c4781a4657d72e7b6 c590f4a9baa278ac7 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @cb1f696989f800c47) (by decide) (by decide)

def c6e045d568f36c3b2 : Rule (edge c3c28d6a26825ec41) :=
  labelled_rule c3c28d6a26825ec41 ca16297da4a5f5cfb c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @cc97cc3c648d9a0b2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s119cap (r t : ℕ) : s119cost r t≤1 := by
  have core : s119coreCost t≤0 := by unfold s119coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s119coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s119cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s120cap (r t : ℕ) : s120cost r t≤1 := by
  have core : s120coreCost t≤0 := by unfold s120coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s120coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s120cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

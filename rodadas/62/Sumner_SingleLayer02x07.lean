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
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c5dd189a184ab35f3 : PortOrder.Middle (edge c05b13449a2df1e80) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c05b13449a2df1e80) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (15,14,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c05b13449a2df1e80) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce704ec6180c9334f : Universal (edge c12b8f70c37f1dff3) 20 :=
  combine_pieces c12b8f70c37f1dff3 c96c41e37559dd2b6 cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cbc9e560ed3051062) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

def c2ce95b7caa706234 : Rule (edge c4c70573a71a1d9a7) :=
  labelled_rule c4c70573a71a1d9a7 c610b7f39ce6e06a1 cfa0d9411e073e396 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c9de52e7865b88c98) (by decide) (by decide)

theorem ca21fa11e7cca9f77 : PortOrder.Middle (edge cab2ac5d3b3e7bf2a) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cab2ac5d3b3e7bf2a) cde678aa0c130794b 37 17 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (15,14,true,0), (18,8,true,0), (19,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cab2ac5d3b3e7bf2a) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c1e37af21247a755d : Rule (edge c7b8da36849eddc48) :=
  labelled_rule c7b8da36849eddc48 c8fc51f7eb37c7936 cfa0d9411e073e396 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @c9de52e7865b88c98) (by decide) (by decide)

theorem c09cca6f6f7d94980 : PortOrder.Middle (edge c79d63f811de36f46) 39 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c79d63f811de36f46) ca78d60f71c41ab86 39 17 19 {8}
    [(7,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,8,false,0), (17,8,false,0), (18,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (19,8,false,0), (15,14,false,0), (20,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c79d63f811de36f46) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ca8b072d80b02c3d6 : Rule (edge cbc7b7a9b532ecd17) :=
  labelled_rule cbc7b7a9b532ecd17 c0ac2352b3caf5ecb cfa0d9411e073e396 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 10 (by exact @ca55cf2462b51fe6b) (by exact @c9de52e7865b88c98) (by decide) (by decide)

def cbf7e2a10e749fb8c : Rule (edge cf782371f2e825ba7) :=
  labelled_rule cf782371f2e825ba7 c0ac2352b3caf5ecb c147beb9bb9d8fad7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @ca55cf2462b51fe6b) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c3a5548beb809664c : PortOrder.Middle (edge cb6fb09063bde7cb4) 31 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb6fb09063bde7cb4) cfaf2d9bf7de09a36 31 13 15 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (10,8,false,0), (15,14,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb6fb09063bde7cb4) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c64de1d882c8d1b60 : Universal (edge caac5b5cfd239f78f) 10 :=
  combine_pieces caac5b5cfd239f78f cfa0d9411e073e396 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @c9de52e7865b88c98) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cdf7508cd9e292b4c : Rule (edge ccbbd32d2a5d90fcf) :=
  labelled_rule ccbbd32d2a5d90fcf caa9b670edd814cb1 c42e61edf586c36ee ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 9 (by exact @c834a1ebfbea65086) (by exact @c11ab24de65d1e436) (by decide) (by decide)

def c2c37e3c976aceaea : Rule (edge ccbbd32d2a5d90fcf) :=
  labelled_rule ccbbd32d2a5d90fcf cab09b8411fb99fe2 c582ae9482c476242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @ce3940088ab814865) (by decide) (by decide)

theorem c8d940268151d5a0c : Universal (edge cbbb4c77f648f2890) 13 :=
  combine_pieces cbbb4c77f648f2890 c65e7cadb0bbe655b cfbb457d060ee95f4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @c1efcd1d7c2819c67) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem c86c964611dc8b34a : PortOrder.Middle (edge c3ffe6394796d2385) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3ffe6394796d2385) ccd06ab1493bf4351 33 14 18 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (12,0,true,0), (8,7,false,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,14,false,0), (17,8,false,0), (6,4,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3ffe6394796d2385) (edge c4781a4657d72e7b6) ccd06ab1493bf4351 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2ed2148434ae6910 : Rule (edge ce8c7a1046f98bcad) :=
  labelled_rule ce8c7a1046f98bcad ca282e1e1c9e3dbd2 c582ae9482c476242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @ce3940088ab814865) (by decide) (by decide)

theorem c391fb966ddf69394 : Universal (edge cc1e6b3bd7034d066) 19 :=
  combine_pieces cc1e6b3bd7034d066 c16c79a23bb67a484 cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 12 (by exact @c8fd761d728921ebc) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

theorem c05d9ea44810f2571 : PortOrder.Middle (edge c1ace6c38828a08b6) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1ace6c38828a08b6) cbabba3f45cb27c6c 35 15 19 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (12,0,true,0), (8,7,false,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (14,13,true,0), (15,14,false,0), (18,8,false,0), (6,4,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1ace6c38828a08b6) (edge c4781a4657d72e7b6) cbabba3f45cb27c6c {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbeb96ccf89fee6fa : Universal (edge c04864ccdc94163c5) 20 :=
  combine_pieces c04864ccdc94163c5 c1e9a23e9944f1979 cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cc1895bc35dc55235) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

theorem c6d04a4f2f5c61d18 : PortOrder.Middle (edge cd942126bf422492f) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd942126bf422492f) cde678aa0c130794b 37 16 19 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (18,8,false,0), (19,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd942126bf422492f) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c4039fd3b9d20addd : Rule (edge c71bb0f31419789bf) :=
  labelled_rule c71bb0f31419789bf c610b7f39ce6e06a1 c676a08db7526f78d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4, .inl 5]).get
    6 5 (by exact @c3ce7e2d578d5b7e1) (by exact @c25a020e1a41ffef7) (by decide) (by decide)

def cd3518a632619cdef : Rule (edge c71bb0f31419789bf) :=
  labelled_rule c71bb0f31419789bf c7f27ef9b1f26ba5f ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @c5386fa7250073d7f) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

theorem cf217b151dbf25eb6 : PortOrder.Middle (edge c0c5b52a3b5e84642) 39 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0c5b52a3b5e84642) ca78d60f71c41ab86 39 17 19 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (18,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (19,8,false,0), (15,14,false,0), (20,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0c5b52a3b5e84642) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c86e3d9992fc4e286 : PortOrder.Middle (edge c4e0b0d43740c5078) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4e0b0d43740c5078) c6b31a1b35ea4735d 33 14 18 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4e0b0d43740c5078) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1544c70a784b0a1f : Universal (edge c9b12838e339d483c) 10 :=
  combine_pieces c9b12838e339d483c cfa0d9411e073e396 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @c9de52e7865b88c98) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c327c3df7936e3c8d : Rule (edge c70d2a206a253cfc2) :=
  labelled_rule c70d2a206a253cfc2 c52f71ffa3a6dcd08 c582ae9482c476242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @ce3940088ab814865) (by decide) (by decide)

theorem c70765e5b97886e26 : PortOrder.Middle (edge cb44680fab6c86b06) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb44680fab6c86b06) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (9,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (10,8,false,0), (11,8,false,0), (18,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb44680fab6c86b06) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc27398365d685ae5 : Rule (edge c363d3a53e90a7f1a) :=
  labelled_rule c363d3a53e90a7f1a c4038fb9b25c265fd c8807c1ece78be7da ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 6 (by exact @cc08c759421f57f75) (by exact @cbcad2ae792ea63b9) (by decide) (by decide)

def cdf1f7a55fadc2c9a : Rule (edge c363d3a53e90a7f1a) :=
  labelled_rule c363d3a53e90a7f1a c2be4a491bcf37cda ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @c3c9adf61a4170915) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

theorem c5802d6f01beb3a7a : PortOrder.Middle (edge c12c2c7b49010246c) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c12c2c7b49010246c) cde678aa0c130794b 37 16 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (18,8,false,0), (19,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c12c2c7b49010246c) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def caf041c9a8e47593c : Rule (edge cb85db8d84d7b0900) :=
  labelled_rule cb85db8d84d7b0900 c23c160a343dda29e c8807c1ece78be7da ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 6 (by exact @c3eac7d81e22cfc6b) (by exact @cbcad2ae792ea63b9) (by decide) (by decide)

def c6002d3d27ae9661f : Rule (edge cb85db8d84d7b0900) :=
  labelled_rule cb85db8d84d7b0900 c0b149af1820c471a ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @cf7b5129eaf284fbc) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

theorem cd9cd4ea6c11ce066 : PortOrder.Middle (edge c0f20fa7c37b9e40f) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0f20fa7c37b9e40f) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0f20fa7c37b9e40f) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc3575a8278c7c9d9 : Universal (edge c2cc37e5bd6b42d3c) 10 :=
  combine_pieces c2cc37e5bd6b42d3c cfa0d9411e073e396 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @c9de52e7865b88c98) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc9d242df182b17ab : Rule (edge cb74cf409d4639be6) :=
  labelled_rule cb74cf409d4639be6 c333a878e83ea8d96 ceb550e87f3891e59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @cd419a4c725c3e08e) (by decide) (by decide)

def c9e7fe584acd9cef0 : Rule (edge c655a535b44cceb3d) :=
  labelled_rule c655a535b44cceb3d c318e866e782d32cc ceb550e87f3891e59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @cdc2b1b079392c4a9) (by exact @cd419a4c725c3e08e) (by decide) (by decide)

theorem cf5ee67fd0f647724 : PortOrder.Middle (edge c473b01104bfae3f2) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge c473b01104bfae3f2) c9521abfaa0da19ff 13 6 6 {4}
    [(3,4,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0), (0,3,true,0), (1,0,false,0), (2,1,false,0), (5,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c473b01104bfae3f2) (edge c4781a4657d72e7b6) c9521abfaa0da19ff {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c50d52cc2fc2894db : Rule (edge c473b01104bfae3f2) :=
  labelled_rule c473b01104bfae3f2 c4781a4657d72e7b6 ceb550e87f3891e59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @cd419a4c725c3e08e) (by decide) (by decide)

def c9e14b7694bc54d64 : Rule (edge c473b01104bfae3f2) :=
  labelled_rule c473b01104bfae3f2 ccd9446f012d0df66 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @cf9cbc18aea842fd6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce5b889dd7d1db28a : Rule (edge c473b01104bfae3f2) :=
  labelled_rule c473b01104bfae3f2 cedf3f532e55bdb6f ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 3 (by exact @c5a33ff8fc5c85b1c) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def c4d0d072860a5416f : Rule (edge c473b01104bfae3f2) :=
  labelled_rule c473b01104bfae3f2 c506505ea77394bb5 c75684073a7ae93f0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cb142fda6b4b1d587) (by decide) (by decide)

theorem s68cap (r t : ℕ) : s68cost r t≤0 := by
  have core : s68coreCost t≤0 := by unfold s68coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s68coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s68cost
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

theorem cfb2e58a83e476b6d : Universal (edge c142353065f7ccea2) 12 :=
  combine_pieces c142353065f7ccea2 ca7041f2c8a3cbc40 c27c76a3e73056bc9 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c7ef576e8d13563da) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def cc670aa022722fdad : Rule (edge c249617d152dc9935) :=
  labelled_rule c249617d152dc9935 ce7958b67b4d8b11b c92db8536e87fcf72 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @c61f5e214561d07a1) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem cf671c993c8279869 : Universal (edge c1a7514671493f7ae) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c1a7514671493f7ae) 24 _ R ht size
  intro U _ R ht size
  exact c6d38116b86184110.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cd1bd734aadb5605d : Universal (edge c67047de3d03fe05a) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c67047de3d03fe05a) 26 _ R ht size
  intro U _ R ht size
  exact c4bead2e43968916e.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c68b1e4eef8175a04 : PortOrder.Middle (edge c0ecd0c755edcd326) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0ecd0c755edcd326) c18ae735e395f6614 28 12 15 {0}
    [(8,0,true,0), (2,8,true,0), (1,2,false,0), (3,2,false,0), (9,1,false,0), (4,3,true,0), (10,9,true,0), (5,4,true,0), (11,10,false,0), (6,5,false,0), (7,5,false,0), (12,11,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0ecd0c755edcd326) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3f3b80f71d6fee76 : Universal (edge c55c672d5cb4fd066) 16 :=
  combine_pieces c55c672d5cb4fd066 cdc11cbfe32f5d516 cbae3feb513102b2d ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7, .inr 8]).get
    8 11 (by exact @cfad4b4f154018f3f) (by exact @ca0d623bc6f942077) (by decide) (by decide)

def c8d31b8a7b41b6e6e : Rule (edge c8aec74421afabc8f) :=
  labelled_rule c8aec74421afabc8f c506505ea77394bb5 c460da45e61e1a88c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c99a9f8544176cc6e) (by decide) (by decide)

def c1e6e004c2b43f255 : Rule (edge c8aec74421afabc8f) :=
  labelled_rule c8aec74421afabc8f ce7958b67b4d8b11b cca39c7de4ad11676 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @c61f5e214561d07a1) (by exact @c841a34b35e76a201) (by decide) (by decide)

theorem c34d20d2c5e3fb70a : Universal (edge c2c28c1864e1f404d) 10 :=
  combine_pieces c2c28c1864e1f404d c27c76a3e73056bc9 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @c40a0fc49f0a78677) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3fcbe8e89cdfb855 : Rule (edge c878e72e47dd4791a) :=
  labelled_rule c878e72e47dd4791a c3e2c7fa60d5aaeb4 cc7707ae0641310ee ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c37f2ee7c0f690f4f) (by decide) (by decide)

theorem cbb86daa192804ccd : Universal (edge cab49af02864f4faf) 11 :=
  combine_pieces cab49af02864f4faf c27c76a3e73056bc9 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @c40a0fc49f0a78677) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c204f23598d666db1 : Rule (edge c73cb432143519c55) :=
  labelled_rule c73cb432143519c55 ce9a9fe1773e586bb cc7707ae0641310ee ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @c37f2ee7c0f690f4f) (by decide) (by decide)

theorem cd553ba1c4fac269c : Universal (edge c7e8d89082abce7f4) 11 :=
  combine_pieces c7e8d89082abce7f4 c872db384c355feb9 c74f2fd5e23d30d90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 4 (by exact @ce68d37d6dfcee732) (by exact @c6ea225e13250ad2f) (by decide) (by decide)

def cdf39e2f4efd1bb53 : Rule (edge c1d17bcc8cc3e589c) :=
  labelled_rule c1d17bcc8cc3e589c ce7958b67b4d8b11b c99e2fdd448761175 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @c61f5e214561d07a1) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem cb24ba672d786d8b4 : PortOrder.Middle (edge c2bd6ce216b736a10) 29 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2bd6ce216b736a10) c787eba87ada9d520 29 13 15 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2bd6ce216b736a10) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9d321d98836ec91d : Rule (edge cb77a2d9fbea25e87) :=
  labelled_rule cb77a2d9fbea25e87 c333a878e83ea8d96 c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def ccd0022096f3acee6 : Rule (edge c8b72b29964ea57bf) :=
  labelled_rule c8b72b29964ea57bf ce7958b67b4d8b11b c780957433c58d711 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @c61f5e214561d07a1) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

def c37e48782012b8ef9 : Rule (edge c8b72b29964ea57bf) :=
  labelled_rule c8b72b29964ea57bf c318e866e782d32cc c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def c428a3bd005e2cb8a : Rule (edge cabba2ad7930d3572) :=
  labelled_rule cabba2ad7930d3572 ce7958b67b4d8b11b ce626dbab01b6386f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @c61f5e214561d07a1) (by exact @cfc391206943aea8b) (by decide) (by decide)

def c9d43a1738b547b34 : Rule (edge cabba2ad7930d3572) :=
  labelled_rule cabba2ad7930d3572 c39922b1b82fd3bdd c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def c173d79786d6694b8 : Rule (edge c185926d418f1c801) :=
  labelled_rule c185926d418f1c801 c4038fb9b25c265fd c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

theorem ce04871c88e2ea028 : Universal (edge ca801b8869943eb31) 15 :=
  combine_pieces ca801b8869943eb31 c34c48e5c53b21761 cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 8 (by exact @c4ce36e91b7f556f8) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem cb413944b34103a4f : Universal (edge c8847455b4816f51b) 16 :=
  combine_pieces c8847455b4816f51b c96c41e37559dd2b6 cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cbc9e560ed3051062) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem c45cc1cbc7225561e : Universal (edge ceffb5f764ef9e56f) 8 :=
  combine_pieces ceffb5f764ef9e56f c27c76a3e73056bc9 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @c40a0fc49f0a78677) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cf073d6d3f321b2bf : Universal (edge c8f637b454dfed535) 15 :=
  combine_pieces c8f637b454dfed535 c16c79a23bb67a484 cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 8 (by exact @c8fd761d728921ebc) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem cf857333a45a37a93 : Universal (edge ca416c2298bfbb0bf) 16 :=
  combine_pieces ca416c2298bfbb0bf c1e9a23e9944f1979 cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cc1895bc35dc55235) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem s69cap (r t : ℕ) : s69cost r t≤0 := by
  have core : s69coreCost t≤0 := by unfold s69coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s69coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s69cost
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

theorem cf93bde5399cc4ded : Universal (edge cbd2c0f7221fad71c) 12 :=
  combine_pieces cbd2c0f7221fad71c caa9b670edd814cb1 c27c76a3e73056bc9 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c834a1ebfbea65086) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

noncomputable def c1b54a7f6dd2267b1 : PortOrder.Rule (edge c9cdd84ee7e7a0f6c) :=
  PortOrder.labelled c9cdd84ee7e7a0f6c (PortOrder.four 4 0 6 0) (PortOrder.four 4 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c6f5b1766a18fc990 c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c6f5b1766a18fc990 c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @cc959cc3487e55d2f) (by exact @c7227043c9b76d235))
    ce89290af1a2fbf8d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9cdd84ee7e7a0f6c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c6f5b1766a18fc990 c506505ea77394bb5) p)) (ce89290af1a2fbf8d e.1) (ce89290af1a2fbf8d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c28885d9abdf63fbf : Rule (edge c3ff68782138a0156) :=
  labelled_rule c3ff68782138a0156 c5fa1991a316e0827 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c3d6726c4a0cd3f0b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc366855d0a9678ec : Rule (edge cf62085cb20f99b0f) :=
  labelled_rule cf62085cb20f99b0f ce7958b67b4d8b11b c27396d2ad60d9246 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @c61f5e214561d07a1) (by exact @cda1f5a98141149ef) (by decide) (by decide)

def c62520381020fb2bf : Rule (edge cf62085cb20f99b0f) :=
  labelled_rule cf62085cb20f99b0f c74b2f5a4970592bd c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @ca03b222811f10a4d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9b27e7acd8431906 : PortOrder.Middle (edge c3c222706d23b9d13) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3c222706d23b9d13) ca93bb86bb28d224c 13 6 6 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (2,3,false,0), (1,2,true,0), (7,1,false,0), (0,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3c222706d23b9d13) (edge c4781a4657d72e7b6) ca93bb86bb28d224c {4} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce51dc02fd276a9d3 : Rule (edge c3c222706d23b9d13) :=
  labelled_rule c3c222706d23b9d13 c506505ea77394bb5 c93dfae1086eb433d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @cd2701dd5acf1a336) (by decide) (by decide)

def c6a6176059084cfb1 : Rule (edge c3c222706d23b9d13) :=
  labelled_rule c3c222706d23b9d13 cccf63f9c6254f23a c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @c16dbeef4c2d2253e) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cfad5ce935c76ee3e : PortOrder.Rule (edge c3ff68782138a0156) :=
  PortOrder.labelled c3ff68782138a0156 (PortOrder.four 4 0 7 0) (PortOrder.four 4 0 8 0) (PortOrder.four 11 0 8 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c1455d859585dcebc c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c1455d859585dcebc c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c98fecefa9ca8977c) (by exact @c7227043c9b76d235))
    c5ae7e3f1529651d2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3ff68782138a0156.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c1455d859585dcebc c506505ea77394bb5) p)) (c5ae7e3f1529651d2 e.1) (c5ae7e3f1529651d2 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c7459eb222e187071 : Rule (edge c8986322f56e6a9f2) :=
  labelled_rule c8986322f56e6a9f2 ce7958b67b4d8b11b c61c0e340bc2fa168 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    4 5 (by exact @c61f5e214561d07a1) (by exact @c702a2437bd6fe094) (by decide) (by decide)

def c49cdf7b8c0f643b5 : Rule (edge c8986322f56e6a9f2) :=
  labelled_rule c8986322f56e6a9f2 c1fbf6d32ad0cb882 c27c76a3e73056bc9 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1]).get
    2 8 (by exact @cb9ea8b28f7e03af2) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

theorem c73c9c451d07682ae : Universal (edge ca4cb214bf5a04716) 10 :=
  combine_pieces ca4cb214bf5a04716 c4369372cb084ce0d c74f2fd5e23d30d90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    8 4 (by exact @c25efd0c4d5bf8701) (by exact @c6ea225e13250ad2f) (by decide) (by decide)

theorem c898dcc4ad6a20b9c : PortOrder.Middle (edge c24c4f136c06cf3dc) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c24c4f136c06cf3dc) c18ae735e395f6614 28 12 15 {0}
    [(8,0,true,0), (2,8,true,0), (1,2,false,0), (3,2,false,0), (9,1,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (11,10,false,0), (6,5,true,0), (7,5,true,0), (12,11,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c24c4f136c06cf3dc) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0bcd09221174ffc0 : Universal (edge ca56a7e4a768ce7e5) 16 :=
  combine_pieces ca56a7e4a768ce7e5 cdc11cbfe32f5d516 c2579e5396c1563d7 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7, .inr 8]).get
    8 11 (by exact @cfad4b4f154018f3f) (by exact @c31a37cbb7ed886de) (by decide) (by decide)

theorem ccf82519afec8363a : PortOrder.Middle (edge cd09ff1aa5e051874) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd09ff1aa5e051874) c28ee27672f087794 30 13 16 {0}
    [(8,0,true,0), (13,0,true,0), (2,8,true,0), (1,2,false,0), (3,2,false,0), (9,1,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (11,10,false,0), (6,5,true,0), (7,5,true,0), (12,11,true,0), (14,0,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd09ff1aa5e051874) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cce505335cd200cb5 : Rule (edge c4423a36a263db833) :=
  labelled_rule c4423a36a263db833 c3e2c7fa60d5aaeb4 c27c76a3e73056bc9 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

theorem c29606831b3f0772f : PortOrder.Middle (edge c93f309edc2b23d20) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c93f309edc2b23d20) c35af190439e57325 32 13 18 {0}
    [(8,0,true,0), (13,0,true,0), (2,8,true,0), (1,2,false,0), (3,2,false,0), (9,1,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (11,10,false,0), (6,5,true,0), (7,5,true,0), (12,11,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c93f309edc2b23d20) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c085796662556d128 : Universal (edge cae3fa038fad85515) 19 :=
  combine_pieces cae3fa038fad85515 c21d6b4b6e2e72874 cb4f21d04a25d75df ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inr 6, .inr 7, .inr 8, .inr 9, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

theorem c1318627ea381b227 : PortOrder.Middle (edge c3a4e254d3a4bdfe0) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3a4e254d3a4bdfe0) c2ac5dcf935317cd9 34 14 18 {0}
    [(8,0,true,0), (13,0,true,0), (14,0,true,0), (2,8,true,0), (1,2,false,0), (3,2,false,0), (9,1,false,0), (4,3,true,0), (10,9,true,0), (5,4,false,0), (11,10,false,0), (6,5,true,0), (7,5,true,0), (12,11,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3a4e254d3a4bdfe0) (edge c4781a4657d72e7b6) c2ac5dcf935317cd9 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c73703438da38d1b5 : Universal (edge c5b0f516b2a10b20d) 20 :=
  combine_pieces c5b0f516b2a10b20d c66fe8c4eedcf99b7 cb4f21d04a25d75df ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inr 6, .inr 7, .inr 8, .inr 9, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

def ccb68dc043634cabc : Rule (edge c3a4e254d3a4bdfe0) :=
  labelled_rule c3a4e254d3a4bdfe0 c21d6b4b6e2e72874 c747456c520e9f640 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 19 (by exact @c96a43e456a0e89a4) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem c0455f08d3e27ac58 : Universal (edge c3848f68961143033) 21 :=
  combine_pieces c3848f68961143033 c7fad7dbefe3c57fe cb4f21d04a25d75df ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inr 6, .inr 7, .inr 8, .inr 9, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

def c561ec854a6b04dae : Rule (edge c87aaa64551350fce) :=
  labelled_rule c87aaa64551350fce c66fe8c4eedcf99b7 c747456c520e9f640 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @c05e2d8f6662d9e7a) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

def cb872178dabff77d3 : Rule (edge c896d2bc18c345cc4) :=
  labelled_rule c896d2bc18c345cc4 c7fad7dbefe3c57fe c747456c520e9f640 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @c4e779bf0a02d3a83) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

def ced60aa660ff56993 : Rule (edge c4a54ad2acf0df7a7) :=
  labelled_rule c4a54ad2acf0df7a7 c2173d6f991883e70 c747456c520e9f640 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c7296313d02fa6288) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem cec19622c6f178a71 : PortOrder.Middle (edge c0644aa1333426718) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0644aa1333426718) c787eba87ada9d520 29 12 15 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0644aa1333426718) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce6eff2c2c389ecb5 : PortOrder.Middle (edge cc2bb0fd2c6af46ed) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc2bb0fd2c6af46ed) cfaf2d9bf7de09a36 31 13 18 {8}
    [(7,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc2bb0fd2c6af46ed) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c238da0e10281711a : PortOrder.Middle (edge ca91877a973064aa9) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca91877a973064aa9) c6b31a1b35ea4735d 33 14 19 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca91877a973064aa9) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c0e4edb510d78945c : Rule (edge c50896657a08b8292) :=
  labelled_rule c50896657a08b8292 c23c160a343dda29e c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def cab0191cebb8ab178 : Rule (edge c50896657a08b8292) :=
  labelled_rule c50896657a08b8292 ce7958b67b4d8b11b c754bb933599995cc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    4 12 (by exact @c61f5e214561d07a1) (by exact @c6c42a963d26568b1) (by decide) (by decide)

theorem c48df1a6dfd073abf : Universal (edge ce2f7e885bb9b4c8f) 20 :=
  combine_pieces ce2f7e885bb9b4c8f c34c48e5c53b21761 cb4f21d04a25d75df ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @c4ce36e91b7f556f8) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

theorem ca2695e4a0f7cde16 : PortOrder.Middle (edge c73d850e1a5b47271) 35 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c73d850e1a5b47271) c18e596bb30af1acf 35 16 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c73d850e1a5b47271) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c47cf07e9deb96b27 : Rule (edge c8ab36a4aa769cf46) :=
  labelled_rule c8ab36a4aa769cf46 c610b7f39ce6e06a1 c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def c1ed7a9ef87ac4ce8 : Rule (edge c8ab36a4aa769cf46) :=
  labelled_rule c8ab36a4aa769cf46 ce7958b67b4d8b11b c31a315bceec507b8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @c61f5e214561d07a1) (by exact @cae352701552748f8) (by decide) (by decide)

theorem cad81c993abf0e38d : Universal (edge ceb3b4032fd649368) 21 :=
  combine_pieces ceb3b4032fd649368 c96c41e37559dd2b6 cb4f21d04a25d75df ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cbc9e560ed3051062) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

def c4d6342846b851cac : Rule (edge c67c2f43a46cf5d7e) :=
  labelled_rule c67c2f43a46cf5d7e c69d8d0d152c89ee5 c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @cc9f72d394a53c4be) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

def c17f35fc19f648719 : Rule (edge ce0722814ce2522a4) :=
  labelled_rule ce0722814ce2522a4 c014a5221047c15a2 c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @cc8b27ec988f3f5f0) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem cdf082abae673b1e9 : PortOrder.Middle (edge c2cd6991836267a7d) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2cd6991836267a7d) c6a814d9e967bd88b 31 13 17 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (12,0,false,0), (8,7,false,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (14,13,false,0), (15,14,true,0), (11,8,false,0), (6,4,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2cd6991836267a7d) (edge c4781a4657d72e7b6) c6a814d9e967bd88b {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc26250f6976fe065 : Rule (edge c8b12616b42e581fe) :=
  labelled_rule c8b12616b42e581fe c333a878e83ea8d96 c23b9a3001254fb0e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @c33218897806b1728) (by decide) (by decide)

def c546a686b9216b1a1 : Rule (edge c8b12616b42e581fe) :=
  labelled_rule c8b12616b42e581fe cab09b8411fb99fe2 c2c774f5b319b9aa1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @c30a81c0e10b8ef08) (by exact @c4e2d5798643819f9) (by decide) (by decide)

def c74f23c18c23a4e3b : Rule (edge cb636cbaa71070ae1) :=
  labelled_rule cb636cbaa71070ae1 cab09b8411fb99fe2 c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

theorem cb277ff8107c4d9e0 : PortOrder.Middle (edge c94b82ceaf57d1433) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c94b82ceaf57d1433) ccd06ab1493bf4351 33 13 18 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (12,0,false,0), (8,7,false,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (14,13,false,0), (15,14,true,0), (11,8,false,0), (17,8,false,0), (6,4,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c94b82ceaf57d1433) (edge c4781a4657d72e7b6) ccd06ab1493bf4351 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc9cd5a1f55718e4f : Universal (edge ce6da8f8431d9b387) 20 :=
  combine_pieces ce6da8f8431d9b387 c16c79a23bb67a484 cb4f21d04a25d75df ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @c8fd761d728921ebc) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

theorem c3819163cc096f10d : PortOrder.Middle (edge cf5511ce25870c9d8) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf5511ce25870c9d8) c18e596bb30af1acf 35 14 18 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (18,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf5511ce25870c9d8) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3792659b25f501d1 : Rule (edge cbc1048bd6cd0b52b) :=
  labelled_rule cbc1048bd6cd0b52b ce7958b67b4d8b11b c1c9b04fb126f54b5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @c61f5e214561d07a1) (by exact @cd4413e77056e9739) (by decide) (by decide)

theorem c4bc857008ccf08fe : Universal (edge cbfa6c885bbf89462) 21 :=
  combine_pieces cbfa6c885bbf89462 c1e9a23e9944f1979 cb4f21d04a25d75df ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cc1895bc35dc55235) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

def cd679f0c1b7376b80 : Rule (edge cf5511ce25870c9d8) :=
  labelled_rule cf5511ce25870c9d8 c7ee418bb889beef0 c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @cb03968306f208b9c) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

def c1cec277176c8061f : Rule (edge ccaa7f23356816cb5) :=
  labelled_rule ccaa7f23356816cb5 c7f27ef9b1f26ba5f c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @c5386fa7250073d7f) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem cec07dc33fb503e7c : PortOrder.Middle (edge cdaf3337da0a03e03) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdaf3337da0a03e03) c6b31a1b35ea4735d 33 13 18 {8}
    [(7,8,true,0), (16,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (17,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdaf3337da0a03e03) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc43c25793d9a4fd9 : Rule (edge c597ec5fbec035c83) :=
  labelled_rule c597ec5fbec035c83 c333a878e83ea8d96 c460da45e61e1a88c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c99a9f8544176cc6e) (by decide) (by decide)

theorem c4d69abf2199006f8 : PortOrder.Middle (edge c4a89b92b932d2fc3) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4a89b92b932d2fc3) c18e596bb30af1acf 35 14 18 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (18,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4a89b92b932d2fc3) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cedef907614889930 : Rule (edge c9178c841c530038c) :=
  labelled_rule c9178c841c530038c c4038fb9b25c265fd c460da45e61e1a88c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c99a9f8544176cc6e) (by decide) (by decide)

def c6730fc514b7c7fbe : Rule (edge c4a89b92b932d2fc3) :=
  labelled_rule c4a89b92b932d2fc3 c2be4a491bcf37cda c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @c3c9adf61a4170915) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

def c544648179b351cde : Rule (edge c30026c29f5f73d90) :=
  labelled_rule c30026c29f5f73d90 c0b149af1820c471a c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @cf7b5129eaf284fbc) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem c6185aed337b5fa93 : PortOrder.Middle (edge c202e76f850684c3c) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c202e76f850684c3c) c18e596bb30af1acf 35 14 18 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (18,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c202e76f850684c3c) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8e05a776ddff93ad : Rule (edge c202e76f850684c3c) :=
  labelled_rule c202e76f850684c3c cdc02e8a138f99634 c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @ca56b91a581e8b1a1) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem s70cap (r t : ℕ) : s70cost r t≤0 := by
  have core : s70coreCost t≤0 := by unfold s70coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s70coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s70cost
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

theorem c1781d0218247cd62 : Universal (edge c107b0d3a90557a1f) 12 :=
  combine_pieces c107b0d3a90557a1f cb11abcded330090b ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @c3eaa57b0f3ae2a5f) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c4c3591b7921127d4 : Rule (edge cbd2d4712b9cbdd86) :=
  labelled_rule cbd2d4712b9cbdd86 ca7041f2c8a3cbc40 c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @c7ef576e8d13563da) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def c4811756b0b3d2e25 : Rule (edge cbd2d4712b9cbdd86) :=
  labelled_rule cbd2d4712b9cbdd86 ce7958b67b4d8b11b c8be1d2b965ac5d02 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @c61f5e214561d07a1) (by exact @cb5a683a040a31d0c) (by decide) (by decide)

theorem ca14c473c120c0899 : Universal (edge c6330b321cca013aa) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c6330b321cca013aa) 24 _ R ht size
  intro U _ R ht size
  exact c7c758d74aaad4dc0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c6c8c0ab918f9598e : Universal (edge cc42ca786b99fb5d3) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cc42ca786b99fb5d3) 26 _ R ht size
  intro U _ R ht size
  exact cf960cf72790de270.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cd98386e726d94588 : Universal (edge c5fcbce0f07172657) 11 :=
  combine_pieces c5fcbce0f07172657 cb11abcded330090b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @c3eaa57b0f3ae2a5f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c07b970c2f5699312 : Rule (edge c612794870c457478) :=
  labelled_rule c612794870c457478 ce7958b67b4d8b11b ccd5fc972f10e9e6f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @c61f5e214561d07a1) (by exact @c6d00bc8e9f395056) (by decide) (by decide)

theorem cf9870b21a1a8a7bb : Universal (edge c393aa79c0cb3d85d) 11 :=
  combine_pieces c393aa79c0cb3d85d c27c76a3e73056bc9 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @c40a0fc49f0a78677) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c45d1543d217d81f5 : Rule (edge c8473d966dc74a768) :=
  labelled_rule c8473d966dc74a768 ce7958b67b4d8b11b c48d7ff0a65588e9a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 9 (by exact @c61f5e214561d07a1) (by exact @c1f3af9dd038bea6e) (by decide) (by decide)

def cf0d614a245986392 : Rule (edge c8473d966dc74a768) :=
  labelled_rule c8473d966dc74a768 ca7041f2c8a3cbc40 cc7707ae0641310ee ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @c7ef576e8d13563da) (by exact @c37f2ee7c0f690f4f) (by decide) (by decide)

theorem c96a0b5cc65bfaf13 : PortOrder.Middle (edge c6073e522c0f9334e) 29 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6073e522c0f9334e) c787eba87ada9d520 29 13 16 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (15,14,false,0), (6,4,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6073e522c0f9334e) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdb4639c7e047f854 : Universal (edge c120421dd9f2a9575) 17 :=
  combine_pieces c120421dd9f2a9575 cdc11cbfe32f5d516 c42c1db516ec4aca8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @cfad4b4f154018f3f) (by exact @c315adaebfe8bd689) (by decide) (by decide)

def cbe5aefaeb79314c8 : Rule (edge c41056e094091da24) :=
  labelled_rule c41056e094091da24 c67cb268483854c66 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @c136229ee7d61bf70) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c671d02d057c9dfa1 : Rule (edge c41056e094091da24) :=
  labelled_rule c41056e094091da24 c4038fb9b25c265fd ca7041f2c8a3cbc40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 6 (by exact @cc08c759421f57f75) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def cf068a231f95839aa : Rule (edge c41056e094091da24) :=
  labelled_rule c41056e094091da24 c7f26bb9220e70106 c2c774f5b319b9aa1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @ccc703347109a2ab0) (by exact @c4e2d5798643819f9) (by decide) (by decide)

def c3ee14ab4b93ec772 : Rule (edge c4403842d15b5e65f) :=
  labelled_rule c4403842d15b5e65f c7f26bb9220e70106 c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

def cf9befc73190dde84 : Rule (edge c4403842d15b5e65f) :=
  labelled_rule c4403842d15b5e65f c4038fb9b25c265fd cb11abcded330090b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c3eaa57b0f3ae2a5f) (by decide) (by decide)

theorem s71cap (r t : ℕ) : s71cost r t≤0 := by
  have core : s71coreCost t≤0 := by unfold s71coreCost; omega
  by_cases enough : 2≤r+2*t+0
  · have fallback : max (s71coreCost t) (2-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s71cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def c7877fbf18d47d0d2 : Rule (edge c282c1a6d5c6784e8) :=
  labelled_rule c282c1a6d5c6784e8 ce7958b67b4d8b11b c147beb9bb9d8fad7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @c61f5e214561d07a1) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c41b3840a6ad3bb9c : Rule (edge cb8bf69b3b29d7392) :=
  labelled_rule cb8bf69b3b29d7392 c1fbf6d32ad0cb882 c147beb9bb9d8fad7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @cb9ea8b28f7e03af2) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c885dc16cb16110e2 : Rule (edge cb8bf69b3b29d7392) :=
  labelled_rule cb8bf69b3b29d7392 c506505ea77394bb5 c3664f634924a8ce2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @c7227043c9b76d235) (by exact @c74ef45de155a059a) (by decide) (by decide)

def c4eba3ef666d81591 : Rule (edge c5bfca1efc9fbb3dd) :=
  labelled_rule c5bfca1efc9fbb3dd ce7958b67b4d8b11b cfa0d9411e073e396 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @c61f5e214561d07a1) (by exact @c9de52e7865b88c98) (by decide) (by decide)

def c17803033e7937a76 : Rule (edge c5bfca1efc9fbb3dd) :=
  labelled_rule c5bfca1efc9fbb3dd caa9b670edd814cb1 c27c76a3e73056bc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @c834a1ebfbea65086) (by exact @c40a0fc49f0a78677) (by decide) (by decide)

theorem c28a5d3da4a689ac0 : Universal (edge cb8429b4b24ad0d7e) 12 :=
  combine_pieces cb8429b4b24ad0d7e cdc11cbfe32f5d516 c9c516601f3a3b60e ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @cfad4b4f154018f3f) (by exact @cf7b807b42b010f4f) (by decide) (by decide)

def c86c1497f287eba4d : Rule (edge c7bf675a39b218e87) :=
  labelled_rule c7bf675a39b218e87 ce7958b67b4d8b11b caaec4a267b523002 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5)]).get
    4 6 (by exact @c61f5e214561d07a1) (by exact @c8aa9d66f68265eb7) (by decide) (by decide)

theorem c50ed144daec8f5ae : PortOrder.Middle (edge caeb25dbe31417f9c) 29 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge caeb25dbe31417f9c) c787eba87ada9d520 29 13 16 {8}
    [(7,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caeb25dbe31417f9c) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c6d096c058a547796 : Rule (edge c86252364db9ccdac) :=
  labelled_rule c86252364db9ccdac ca4f68d3ed35a0fdd c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @c025cfeafa1b3ccf8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c47f66f037c9b406e : Rule (edge c86252364db9ccdac) :=
  labelled_rule c86252364db9ccdac c39922b1b82fd3bdd ce09b700fa10a4305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @c066a270a282d42d0) (by exact @c573916a96abaf2f6) (by decide) (by decide)

def c7de96a33ff267172 : Rule (edge cf33979c40e57966b) :=
  labelled_rule cf33979c40e57966b caa9b670edd814cb1 c0684f665d1cc9ba7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @c834a1ebfbea65086) (by exact @ceb582b0e4f751a73) (by decide) (by decide)

theorem s72cap (r t : ℕ) : s72cost r t≤0 := by
  have core : s72coreCost t≤0 := by unfold s72coreCost; omega
  by_cases enough : 1≤r+2*t+0
  · have fallback : max (s72coreCost t) (1-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s72cost
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 := by omega
    have ht : t=0 := by omega
    rcases hr with rfl|rfl <;> rcases ht with rfl <;> decide

theorem c7f27ed01090332ef : Universal (edge c0cd89bf773dd9d39) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c0cd89bf773dd9d39) 24 _ R ht size
  intro U _ R ht size
  exact c3e912e47c3fe67de.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c9186d05b7b8d21ee : Universal (edge c95f918821edce553) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c95f918821edce553) 26 _ R ht size
  intro U _ R ht size
  exact c93005bea9db34f9a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def c9e2af172d511e232 : PortOrder.Rule (edge c6ba8c9ab6e1d4e33) :=
  PortOrder.labelled c6ba8c9ab6e1d4e33 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cbae3feb513102b2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cbae3feb513102b2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @ca0d623bc6f942077) (by exact @c7227043c9b76d235))
    cabebcacb39c75a50 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6ba8c9ab6e1d4e33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cbae3feb513102b2d c506505ea77394bb5) p)) (cabebcacb39c75a50 e.1) (cabebcacb39c75a50 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cdd55779e2edea613 : PortOrder.Middle (edge ce7f9193f32498573) 29 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce7f9193f32498573) c787eba87ada9d520 29 13 16 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce7f9193f32498573) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf2a68d3d6bf44611 : PortOrder.Middle (edge c66779e5e0f4ff59e) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c66779e5e0f4ff59e) cfaf2d9bf7de09a36 31 13 17 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c66779e5e0f4ff59e) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbfa54cdc4ca8e4ee : PortOrder.Middle (edge cd686f8f18a1c9573) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd686f8f18a1c9573) c6b31a1b35ea4735d 33 13 18 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd686f8f18a1c9573) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c062ab00711f014b5 : Universal (edge caf68843ac6f52c90) 12 :=
  combine_pieces caf68843ac6f52c90 cdc11cbfe32f5d516 cfbb457d060ee95f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @cfad4b4f154018f3f) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem cc7d2bf666643b762 : PortOrder.Middle (edge cc693f716b7b3d562) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc693f716b7b3d562) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc693f716b7b3d562) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc8ffe8389ad49ba6 : PortOrder.Middle (edge c08b82138f3729a2d) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c08b82138f3729a2d) cde678aa0c130794b 37 17 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (18,8,true,0), (19,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c08b82138f3729a2d) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd74dd0c1bf019634 : PortOrder.Middle (edge ce761e72c79353292) 39 19 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce761e72c79353292) ca78d60f71c41ab86 39 19 21 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0), (19,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (20,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce761e72c79353292) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c40652c3c64f08958 : Rule (edge c0af564e6caffe664) :=
  labelled_rule c0af564e6caffe664 c55eac24a92150583 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    10 8 (by exact @cbb62327a5e3c133c) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c2e302c81117ce5d2 : PortOrder.Middle (edge c0fcb94e09562b017) 31 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0fcb94e09562b017) cfaf2d9bf7de09a36 31 14 17 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (11,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0fcb94e09562b017) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccbe2d66b148424b4 : PortOrder.Middle (edge c683cd59bd911dd8e) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c683cd59bd911dd8e) c6b31a1b35ea4735d 33 14 18 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (11,8,true,0), (17,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c683cd59bd911dd8e) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6b3476a589e5c2f8 : PortOrder.Middle (edge c2695755549011152) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2695755549011152) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (17,8,true,0), (18,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2695755549011152) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c08b5da1d4e93f411 : PortOrder.Middle (edge c2cfecc2bf60f6fcb) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2cfecc2bf60f6fcb) cde678aa0c130794b 37 17 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (17,8,true,0), (18,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (19,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2cfecc2bf60f6fcb) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8d80f7d04eb62c5d : PortOrder.Middle (edge cc4a09b4c7c62542b) 39 19 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc4a09b4c7c62542b) ca78d60f71c41ab86 39 19 21 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (17,8,true,0), (18,8,true,0), (19,8,true,0), (20,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc4a09b4c7c62542b) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cab1cd31a758cec5f : Rule (edge cd2f96a663d3a7174) :=
  labelled_rule cd2f96a663d3a7174 c9fbba62f0bd911ca c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    10 7 (by exact @c2f1422d9f2892cef) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c5e44fc36a7daa613 : PortOrder.Middle (edge c7fee665498fca865) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7fee665498fca865) c6b31a1b35ea4735d 33 14 18 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (11,8,true,0), (16,8,false,0), (17,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7fee665498fca865) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd84a24ec21c2f6aa : PortOrder.Middle (edge cf4e75a65743cc82e) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf4e75a65743cc82e) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (18,8,true,0), (16,8,false,0), (17,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf4e75a65743cc82e) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c93c9b3e7f09dfacc : PortOrder.Middle (edge ce70e32c291696c28) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce70e32c291696c28) cde678aa0c130794b 37 17 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (18,8,true,0), (19,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (16,8,false,0), (17,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce70e32c291696c28) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c96becfd3775eea36 : PortOrder.Middle (edge c7e14c57b16bb6a54) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7e14c57b16bb6a54) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (16,8,false,0), (17,8,false,0), (18,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7e14c57b16bb6a54) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c95fe70bc8ffdc513 : Universal (edge cd9b3cbf431da6ec2) 13 :=
  LeafCertificates.relabel cd9b3cbf431da6ec2 c4db1e45658ea882f ([2, 1, 0, 5, 6, 3, 4, 7]).get true (by decide) (by decide) (by exact @c2080e6c5289906f0) (by decide)

theorem s73cap (r t : ℕ) : s73cost r t≤0 := by
  have core : s73coreCost t≤0 := by unfold s73coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s73coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s73cost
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

noncomputable def c279e87c11a1b7033 : PortOrder.Rule (edge cb8475a4f67433bb9) :=
  PortOrder.labelled cb8475a4f67433bb9 (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests c506505ea77394bb5 c1fbf6d32ad0cb882 c5b2e08420dea69ba c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c1fbf6d32ad0cb882 c5b2e08420dea69ba c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cb9ea8b28f7e03af2) (by exact @c692e1110c6817e6b) (by exact @c7227043c9b76d235))
    c4dc65ebd4c4b0431 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb8475a4f67433bb9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c1fbf6d32ad0cb882 c5b2e08420dea69ba c506505ea77394bb5) p)) (c4dc65ebd4c4b0431 e.1) (c4dc65ebd4c4b0431 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c57bc60dcb04b64a4 : PortOrder.Middle (edge c8c4ce77b6181fa13) 28 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8c4ce77b6181fa13) c18ae735e395f6614 28 12 17 {0}
    [(12,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8c4ce77b6181fa13) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc6a5494b02119a9e : PortOrder.Middle (edge c812a9586857f1bb6) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c812a9586857f1bb6) c28ee27672f087794 30 13 17 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (14,0,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c812a9586857f1bb6) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c483421bc656956f1 : PortOrder.Middle (edge ce623f660072486ad) 32 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce623f660072486ad) c35af190439e57325 32 14 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce623f660072486ad) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb2baa30d28e76f99 : PortOrder.Middle (edge cd193b40a89c6a0da) 34 15 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd193b40a89c6a0da) c5a794ffd77619b57 34 15 21 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (16,0,true,0), (17,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd193b40a89c6a0da) (edge c4781a4657d72e7b6) c5a794ffd77619b57 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2e4ac1f2e95365a9 : PortOrder.Middle (edge c17c88a9c137a6553) 36 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c17c88a9c137a6553) cab8b0231d563b825 36 16 21 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (17,0,true,0), (18,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c17c88a9c137a6553) (edge c4781a4657d72e7b6) cab8b0231d563b825 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cce19f96eb11cfd74 : Universal (edge cb543ae73895e6e08) 20 :=
  combine_pieces cb543ae73895e6e08 cace278a55e72c207 c5b2e08420dea69ba ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 11 (by exact @c05e321928f23d297) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem cf0d6c9e37415b1df : PortOrder.Middle (edge cf917b28cc48a2443) 38 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf917b28cc48a2443) cffdb1b77219d4b6d 38 17 21 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (18,0,true,0), (19,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf917b28cc48a2443) (edge c4781a4657d72e7b6) cffdb1b77219d4b6d {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5650a4f83574d6b9 : PortOrder.Middle (edge cd37382d27f7bec09) 40 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd37382d27f7bec09) c7115ccefc9c1e088 40 18 21 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (18,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,9,true,0), (11,9,true,0), (19,0,true,0), (20,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd37382d27f7bec09) (edge c4781a4657d72e7b6) c7115ccefc9c1e088 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2cee6795d8934332 : Rule (edge c422e53258900aae1) :=
  labelled_rule c422e53258900aae1 c506505ea77394bb5 c5952b8f06a3386e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @c7227043c9b76d235) (by exact @cede694a28c1905f5) (by decide) (by decide)

def cfa3d9358f8e0c193 : Rule (edge c422e53258900aae1) :=
  labelled_rule c422e53258900aae1 c6908af8c87dfe9b6 c2c774f5b319b9aa1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @cad6b16d14ebaaee9) (by exact @c4e2d5798643819f9) (by decide) (by decide)

theorem c9084def7934fd21c : PortOrder.Middle (edge c29929a76097359a4) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c29929a76097359a4) c8d4aa22e0a24a807 29 11 16 {12}
    [(11,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c29929a76097359a4) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2db57213a049fb31 : PortOrder.Middle (edge c56ff472118710a7d) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c56ff472118710a7d) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c56ff472118710a7d) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c95a5b49e646400c2 : PortOrder.Middle (edge caacb4913a638ba6c) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge caacb4913a638ba6c) c4ebe8a20e51268a3 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caacb4913a638ba6c) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1950145e69627957 : PortOrder.Middle (edge c5e1b92c0e5a8b2b8) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5e1b92c0e5a8b2b8) c6f4c42ad2995fc58 35 14 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (16,12,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5e1b92c0e5a8b2b8) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cddb0cd22a6dac61e : PortOrder.Middle (edge cda3cc3b1dea301b5) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cda3cc3b1dea301b5) cdf0a28acf3bf3a76 37 15 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (17,12,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cda3cc3b1dea301b5) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c04d0495090401279 : PortOrder.Middle (edge ca59ff7457b7a3b82) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca59ff7457b7a3b82) cc675074238b14520 39 17 21 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0), (18,12,true,0), (19,12,true,0), (20,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca59ff7457b7a3b82) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c56efa600bd0ce244 : PortOrder.Middle (edge c70ea6240f1575dec) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c70ea6240f1575dec) c403f6eac9339131a 41 19 22 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (19,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (6,3,true,0), (20,12,true,0), (21,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c70ea6240f1575dec) (edge c4781a4657d72e7b6) c403f6eac9339131a {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c42d392e049fae9a7 : PortOrder.Middle (edge ca0ed7f27983fbc56) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca0ed7f27983fbc56) cfaf2d9bf7de09a36 31 13 18 {8}
    [(7,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,true,0), (10,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca0ed7f27983fbc56) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9fa4b40b2780b79d : PortOrder.Middle (edge c4efd970d8b3dffd8) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4efd970d8b3dffd8) c6b31a1b35ea4735d 33 14 19 {8}
    [(7,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (9,8,true,0), (10,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4efd970d8b3dffd8) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c65e66c7f60b991b8 : PortOrder.Middle (edge c637d0776f13f120e) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c637d0776f13f120e) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,true,0), (9,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (10,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c637d0776f13f120e) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c902b21978aee1559 : PortOrder.Middle (edge c186516f17d939b5e) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c186516f17d939b5e) cde678aa0c130794b 37 16 21 {8}
    [(7,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (9,8,true,0), (10,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c186516f17d939b5e) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c65db1aa469c9d79b : PortOrder.Middle (edge c790010c3508ee372) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c790010c3508ee372) ca78d60f71c41ab86 39 17 21 {8}
    [(7,8,true,0), (9,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (20,12,false,0), (10,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c790010c3508ee372) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfefa334caf9e5a6b : PortOrder.Middle (edge c147907950a1a609b) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c147907950a1a609b) c6b31a1b35ea4735d 33 14 19 {8}
    [(7,8,true,0), (9,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (10,8,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c147907950a1a609b) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c253cdbf67add8f82 : PortOrder.Middle (edge c2587c88af4e9753a) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2587c88af4e9753a) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (14,12,false,0), (15,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2587c88af4e9753a) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c970e71a2703c7650 : Universal (edge c0c58b722db5aa53d) 20 :=
  combine_pieces c0c58b722db5aa53d ccc69094f58b0e629 c5b2e08420dea69ba ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @ced92ef259ae94775) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c4a882ed303182b29 : PortOrder.Middle (edge c6ec70ed72680cd6e) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6ec70ed72680cd6e) cde678aa0c130794b 37 16 21 {8}
    [(7,8,true,0), (9,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (11,0,true,0), (3,2,true,0), (12,11,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (18,12,false,0), (19,12,false,0), (10,8,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6ec70ed72680cd6e) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca3b7429a86c8c176 : PortOrder.Middle (edge cf2f3fc51ab19eb4c) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf2f3fc51ab19eb4c) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf2f3fc51ab19eb4c) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s74cap (r t : ℕ) : s74cost r t≤0 := by
  have core : s74coreCost t≤0 := by unfold s74coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s74coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s74cost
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

def c4ef34cf8678ae19f : Rule (edge c80e87acb9c469893) :=
  labelled_rule c80e87acb9c469893 c3e2c7fa60d5aaeb4 c55eac24a92150583 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @c446cc96bbc4b7064) (by exact @cbb62327a5e3c133c) (by decide) (by decide)

def c5779d1bfbbe55a33 : Rule (edge c984fbe2bdbb875da) :=
  labelled_rule c984fbe2bdbb875da c3e2c7fa60d5aaeb4 cfbb457d060ee95f4 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 7 (by exact @c446cc96bbc4b7064) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c0fe048135544d01f : Rule (edge c122b479d8ee6e92a) :=
  labelled_rule c122b479d8ee6e92a c3e2c7fa60d5aaeb4 c21a4600e4a95e77c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    6 11 (by exact @c446cc96bbc4b7064) (by exact @c76e2a398403a8873) (by decide) (by decide)

theorem c7ba35918cfc06c4a : PortOrder.Middle (edge c439c7a133549484c) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c439c7a133549484c) c145be67893079c3f 28 12 15 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,true,0), (1,2,false,0), (8,2,false,0), (12,1,true,0), (9,8,false,0), (0,12,false,0), (10,9,true,0), (11,9,true,0), (13,0,true,0), (14,0,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c439c7a133549484c) (edge c4781a4657d72e7b6) c145be67893079c3f {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdf97e6fb59d0d2a1 : Universal (edge cd58ecad440533ce1) 16 :=
  combine_pieces cd58ecad440533ce1 cc4904fb143b6ff8f cd65cd50c3860a9c8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @cd91ffb8e84a7e3c8) (by exact @c05c94d1c03aafd60) (by decide) (by decide)

theorem cca1c132ca182b917 : PortOrder.Middle (edge caa45bc3deaa9d8f5) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge caa45bc3deaa9d8f5) c28ee27672f087794 30 13 17 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,true,0), (11,9,true,0), (14,0,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caa45bc3deaa9d8f5) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c703a94c75a1ee646 : Universal (edge c997eb27059c8e16c) 17 :=
  combine_pieces c997eb27059c8e16c c784bb2917b8a7609 cd65cd50c3860a9c8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @cb1e5c96166b7d73b) (by exact @c05c94d1c03aafd60) (by decide) (by decide)

theorem c6b48b35fd1a8308a : PortOrder.Middle (edge c4c38217280076c3d) 32 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4c38217280076c3d) c35af190439e57325 32 14 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,true,0), (11,9,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4c38217280076c3d) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cca60d1dd54bdbd66 : Universal (edge c33662acc336579fe) 18 :=
  combine_pieces c33662acc336579fe c1e05461cb8b3aad5 cd65cd50c3860a9c8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @cd2492452e96fd7c5) (by exact @c05c94d1c03aafd60) (by decide) (by decide)

def c2273fc6620099755 : Rule (edge ce3bb414ec0b095d6) :=
  labelled_rule ce3bb414ec0b095d6 c3e2c7fa60d5aaeb4 c146d782ce532561f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c5c6fc9ec6fd1f01d) (by decide) (by decide)

theorem c5f1ef684d85ef8be : PortOrder.Middle (edge c83dda208c2ea12cd) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c83dda208c2ea12cd) c8d4aa22e0a24a807 29 12 16 {12}
    [(11,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c83dda208c2ea12cd) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1d0bf7eda85c3d60 : PortOrder.Middle (edge cee014edfabd57a8f) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cee014edfabd57a8f) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cee014edfabd57a8f) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5b49dc2208632103 : PortOrder.Middle (edge c9db679fbb944a57d) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9db679fbb944a57d) cf6b3de6690796862 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9db679fbb944a57d) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb60a8acdf366e803 : PortOrder.Middle (edge c9de2189484edb442) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9de2189484edb442) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (16,12,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9de2189484edb442) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c32df15e44851a6dd : PortOrder.Middle (edge c7f4bee92eaf7ee3e) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7f4bee92eaf7ee3e) cdf0a28acf3bf3a76 37 17 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,false,0), (10,8,false,0), (17,12,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7f4bee92eaf7ee3e) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c037c17261392e2ab : PortOrder.Middle (edge c29fc91b603245672) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c29fc91b603245672) cdbccbc9a29336aa9 31 13 18 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (5,3,true,0), (6,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c29fc91b603245672) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5ab46d39df439212 : PortOrder.Middle (edge cd405e84df77665fb) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd405e84df77665fb) cf6d1568f002a8136 33 14 19 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (5,3,true,0), (6,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd405e84df77665fb) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca36d592a3ae4a520 : PortOrder.Middle (edge cc3e6dcb408ba82e7) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc3e6dcb408ba82e7) c05a36d9339086429 35 15 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (6,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc3e6dcb408ba82e7) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c34546e59a87e5d7f : PortOrder.Middle (edge c7fc28466986c7db7) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7fc28466986c7db7) cf6d1568f002a8136 33 14 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (9,8,true,0), (10,8,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (6,3,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7fc28466986c7db7) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s75cap (r t : ℕ) : s75cost r t≤0 := by
  have core : s75coreCost t≤0 := by unfold s75coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s75coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s75cost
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

def c1f1c5f6c6b30669b : Rule (edge c4db0c5360c6b0628) :=
  labelled_rule c4db0c5360c6b0628 cf6cf3c810e8978c5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @c7bdcbedfb0520b01) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1c14d2a863d8262c : Rule (edge c4db0c5360c6b0628) :=
  labelled_rule c4db0c5360c6b0628 ca62d18ca48b3dfa8 c383e005e8275dc53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    4 4 (by exact @c0438b30a0b68fe7b) (by exact @cf0dde4db00570c81) (by decide) (by decide)

def c20a79b3e7478890b : Rule (edge cc4eb69fa1f06eb2a) :=
  labelled_rule cc4eb69fa1f06eb2a c3e2c7fa60d5aaeb4 ce3fc3c69db0fa508 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @cea3e5aa5c1e8f01d) (by decide) (by decide)

theorem c9aa8b83852cd3372 : PortOrder.Middle (edge c505d95b2a25b68a6) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c505d95b2a25b68a6) c8d212dc4a4c4f098 14 6 7 {5}
    [(4,5,false,0), (2,4,false,0), (1,2,true,0), (3,2,true,0), (8,1,false,0), (0,8,true,0), (6,5,true,0), (7,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c505d95b2a25b68a6) (edge c4781a4657d72e7b6) c8d212dc4a4c4f098 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd6534283c4e7d45b : Universal (edge c87e7b897863e55bd) 8 :=
  combine_pieces c87e7b897863e55bd c64e80e7652d79141 ca0f74dc11734e0c7 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2]).get
    4 5 (by exact @ccbd6a97844f53b95) (by exact @c5001b5a4731e4c70) (by decide) (by decide)

theorem c3f2314a957765d9d : PortOrder.Middle (edge c5f15459eb5f0effa) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5f15459eb5f0effa) c145be67893079c3f 28 13 15 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (2,3,true,0), (1,2,false,0), (8,2,false,0), (12,1,true,0), (9,8,false,0), (0,12,false,0), (10,9,false,0), (11,9,false,0), (13,0,true,0), (14,0,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5f15459eb5f0effa) (edge c4781a4657d72e7b6) c145be67893079c3f {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c955c091977c90570 : Universal (edge c047851abdbc3a4b0) 15 :=
  combine_pieces c047851abdbc3a4b0 cc4904fb143b6ff8f ced1314a759860d6c ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @cd91ffb8e84a7e3c8) (by exact @c9a2dc8b28e8a5a43) (by decide) (by decide)

def cd249880c738fbca1 : Rule (edge c0d1c8fdaaaf87102) :=
  labelled_rule c0d1c8fdaaaf87102 c3e2c7fa60d5aaeb4 c780957433c58d711 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 6 (by exact @c446cc96bbc4b7064) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

theorem c126f15a9b9e40da7 : PortOrder.Middle (edge ce8762efb7f8aa55b) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce8762efb7f8aa55b) c28ee27672f087794 30 14 16 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,false,0), (11,9,false,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce8762efb7f8aa55b) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1102cdcabd14fa67 : Universal (edge c363d43bd3d13ee71) 16 :=
  combine_pieces c363d43bd3d13ee71 c784bb2917b8a7609 ced1314a759860d6c ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 10 (by exact @cb1e5c96166b7d73b) (by exact @c9a2dc8b28e8a5a43) (by decide) (by decide)

theorem c2f0db6b49c526234 : PortOrder.Middle (edge cc394801011682482) 32 15 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc394801011682482) c35af190439e57325 32 15 16 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc394801011682482) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0cae633997ccff80 : Universal (edge cc3f62f8b4f2655c9) 17 :=
  combine_pieces cc3f62f8b4f2655c9 c1e05461cb8b3aad5 ced1314a759860d6c ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 10 (by exact @cd2492452e96fd7c5) (by exact @c9a2dc8b28e8a5a43) (by decide) (by decide)

theorem c6428bd6afef438e5 : PortOrder.Middle (edge c409b6c1ca17c1607) 29 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c409b6c1ca17c1607) c8d4aa22e0a24a807 29 13 15 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c409b6c1ca17c1607) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c10cba8d0cccbcaec : PortOrder.Middle (edge c25e9ddd529900cdd) 31 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c25e9ddd529900cdd) c867746e526138f54 31 14 15 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c25e9ddd529900cdd) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s76cap (r t : ℕ) : s76cost r t≤0 := by
  have core : s76coreCost t≤0 := by unfold s76coreCost; omega
  by_cases enough : 2≤r+2*t+0
  · have fallback : max (s76coreCost t) (2-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s76cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def cfcd5ac77637edfe1 : Rule (edge ce15ebf8e401e1bbc) :=
  labelled_rule ce15ebf8e401e1bbc c4038fb9b25c265fd c38f1a31c6b2c3313 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @cbd607e467676b81a) (by decide) (by decide)

def cab3a83a1c41add0f : Rule (edge c549301e6fb46e2d1) :=
  labelled_rule c549301e6fb46e2d1 c39922b1b82fd3bdd c4038fb9b25c265fd ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @c066a270a282d42d0) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c358d436d1fd1d1bd : Rule (edge c549301e6fb46e2d1) :=
  labelled_rule c549301e6fb46e2d1 c333a878e83ea8d96 ce9a9fe1773e586bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def c9696c6bebf33a655 : Rule (edge c2e68e38de8f71760) :=
  labelled_rule c2e68e38de8f71760 c39922b1b82fd3bdd c19db0833fa45682b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @cce1850632a39c463) (by decide) (by decide)

def c1c09ef7573be1f28 : Rule (edge cf780bd4b764f636b) :=
  labelled_rule cf780bd4b764f636b c7f26bb9220e70106 c4038fb9b25c265fd ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4]).get
    8 4 (by exact @ccc703347109a2ab0) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c59ee75b358e43728 : Rule (edge cf780bd4b764f636b) :=
  labelled_rule cf780bd4b764f636b c4038fb9b25c265fd ce9a9fe1773e586bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def cd4293212f6eea4bd : Rule (edge c1dbac9975dcf4df6) :=
  labelled_rule c1dbac9975dcf4df6 c7f26bb9220e70106 c19db0833fa45682b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 4]).get
    8 9 (by exact @ccc703347109a2ab0) (by exact @cce1850632a39c463) (by decide) (by decide)

theorem c3ebdc256061e5caa : PortOrder.Middle (edge c4e580f8dd0522094) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4e580f8dd0522094) c15cc92ef62ba1cb2 15 4 7 {0}
    [(1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (7,0,true,0), (8,0,true,0), (9,0,true,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4e580f8dd0522094) (edge c4781a4657d72e7b6) c15cc92ef62ba1cb2 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c23b5d5298245c16a : Rule (edge c4e580f8dd0522094) :=
  labelled_rule c4e580f8dd0522094 c506505ea77394bb5 c19db0833fa45682b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @cce1850632a39c463) (by decide) (by decide)

def c83051bf6fb528a1e : Rule (edge c4e580f8dd0522094) :=
  labelled_rule c4e580f8dd0522094 c318e866e782d32cc cbfebf234b80aa94c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @c39f7206cd96ff950) (by decide) (by decide)

theorem s77cap (r t : ℕ) : s77cost r t≤0 := by
  have core : s77coreCost t≤0 := by unfold s77coreCost; omega
  by_cases enough : 2≤r+2*t+0
  · have fallback : max (s77coreCost t) (2-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s77cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def cae8dcc4073bf3523 : Rule (edge cd52e86a9d1c5c133) :=
  labelled_rule cd52e86a9d1c5c133 c23c160a343dda29e ce3334bcc963f9e1a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @ccdf1e78ee0871bde) (by decide) (by decide)

def c7a902af6bcf09228 : Rule (edge c51dbb22147c9b59f) :=
  labelled_rule c51dbb22147c9b59f c23c160a343dda29e c3e84d0c8f9edcac5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c3a8be1aac247e24e) (by decide) (by decide)

def cab326c804ea28fc0 : Rule (edge c90251641c63f1fff) :=
  labelled_rule c90251641c63f1fff c23c160a343dda29e ca218ad3d050d0f62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c2ae317e3cb6dd258) (by decide) (by decide)

theorem c0752779705ca3418 : PortOrder.Middle (edge c735be1c82506dad5) 17 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c735be1c82506dad5) c3f2c4cf583d199fb 17 4 8 {0}
    [(1,0,true,0), (9,0,true,0), (2,1,false,0), (3,2,true,0), (10,0,true,0), (11,0,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c735be1c82506dad5) (edge c4781a4657d72e7b6) c3f2c4cf583d199fb {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c70a7e2b3d44b2907 : Rule (edge c735be1c82506dad5) :=
  labelled_rule c735be1c82506dad5 c4781a4657d72e7b6 c3f82275f85baf926 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c5f7ad680810196ed) (by decide) (by decide)

def c75181dc6c3c9eb14 : Rule (edge c735be1c82506dad5) :=
  labelled_rule c735be1c82506dad5 c4038fb9b25c265fd ca218ad3d050d0f62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c2ae317e3cb6dd258) (by decide) (by decide)

def c96892c04b2940b32 : Rule (edge c735be1c82506dad5) :=
  labelled_rule c735be1c82506dad5 c506505ea77394bb5 c759cb88c4ac2401b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c63a33365f080710b) (by decide) (by decide)

theorem c36af1519d2eec79d : Universal (edge c6b16ee81fbae4f6a) 12 :=
  combine_pieces c6b16ee81fbae4f6a ca8299d08494e788a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @c8054fc39d14e2675) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c3422708a6b49300f : Rule (edge caaf9a0539925354f) :=
  labelled_rule caaf9a0539925354f c7f26bb9220e70106 c3f82275f85baf926 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 4]).get
    8 11 (by exact @ccc703347109a2ab0) (by exact @c5f7ad680810196ed) (by decide) (by decide)

theorem ccf640da14b2c99a8 : Universal (edge cebacce2062298c0e) 9 :=
  LeafCertificates.relabel cebacce2062298c0e c19db0833fa45682b ([4, 1, 5, 0, 2, 3, 6, 7, 8]).get true (by decide) (by decide) (by exact @cce1850632a39c463) (by decide)

def cd59d0c62ff592471 : Rule (edge c614ffa999f958e97) :=
  labelled_rule c614ffa999f958e97 c4038fb9b25c265fd c8ed3cd4dd1b22476 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 15 (by exact @cc08c759421f57f75) (by exact @c0de4af05f74c865d) (by decide) (by decide)

theorem s78cap (r t : ℕ) : s78cost r t≤1 := by
  have core : s78coreCost t≤0 := by unfold s78coreCost; omega
  by_cases enough : 3≤r+2*t+1
  · have fallback : max (s78coreCost t) (3-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s78cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def ce111613c93112546 : Rule (edge cec9ed51f0518e561) :=
  labelled_rule cec9ed51f0518e561 c610b7f39ce6e06a1 c04eae945e7341ca4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 9 (by exact @c3ce7e2d578d5b7e1) (by exact @ce139e66214446db1) (by decide) (by decide)

def c3c65732cefc2c919 : Rule (edge c9103ff74a9aef38d) :=
  labelled_rule c9103ff74a9aef38d c610b7f39ce6e06a1 c9b7d455ca331f2e0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c34788391d3fde4c6) (by decide) (by decide)

def ced9a7d9c9cf9c02d : Rule (edge c510a1c125df20bf2) :=
  labelled_rule c510a1c125df20bf2 c610b7f39ce6e06a1 cd67003f28db37f81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 9 (by exact @c3ce7e2d578d5b7e1) (by exact @c986ad66bea833be6) (by decide) (by decide)

def c63ea77bdf1e32141 : Rule (edge c0e6923febfdf55a8) :=
  labelled_rule c0e6923febfdf55a8 c610b7f39ce6e06a1 ca8299d08494e788a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c8054fc39d14e2675) (by decide) (by decide)

def cfe7c8295f8928e07 : Rule (edge c3be68dfff1bee392) :=
  labelled_rule c3be68dfff1bee392 c23c160a343dda29e ce9a9fe1773e586bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def c263907bd62f1a6df : Rule (edge c3be68dfff1bee392) :=
  labelled_rule c3be68dfff1bee392 c7517c4eb6b9365ab c4038fb9b25c265fd ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5]).get
    10 4 (by exact @c33502228f278a7e3) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c028939337d8b6a96 : Rule (edge c27bd19cb09b7d512) :=
  labelled_rule c27bd19cb09b7d512 c7517c4eb6b9365ab c97655afd089ea702 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 4, .inl 5]).get
    10 5 (by exact @c33502228f278a7e3) (by exact @c3aefcf075e036cc5) (by decide) (by decide)

def cf034fe5572a08858 : Rule (edge c27bd19cb09b7d512) :=
  labelled_rule c27bd19cb09b7d512 c23c160a343dda29e c3e3f381131bad79c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c3bcea2042a0cbdb3) (by decide) (by decide)

theorem s79cap (r t : ℕ) : s79cost r t≤1 := by
  have core : s79coreCost t≤0 := by unfold s79coreCost; omega
  by_cases enough : 4≤r+2*t+1
  · have fallback : max (s79coreCost t) (4-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s79cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

def cccb6fea47eb2f44e : Rule (edge cddd13a591d45a4d1) :=
  labelled_rule cddd13a591d45a4d1 cce9e6d6b97e3d710 c0559f0fc123a0f0c ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 3 (by exact @c10b1b0a4fdb22f29) (by exact @c8a7edd375b315016) (by decide) (by decide)

def c3dc37613488c83ee : Rule (edge cddd13a591d45a4d1) :=
  labelled_rule cddd13a591d45a4d1 ce89b310cf4de7a71 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 4 (by exact @c05841b0a6f9009b5) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c2c1ea1cebf846e7a : Rule (edge cddd13a591d45a4d1) :=
  labelled_rule cddd13a591d45a4d1 cce9d9fbcc9fea0b3 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    7 2 (by exact @cade0ca7a9ce47ae3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd18a8029626c1f63 : Rule (edge cfbff2dcbfdf521ea) :=
  labelled_rule cfbff2dcbfdf521ea cce9e6d6b97e3d710 c20fc357fe67f490b ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @c10b1b0a4fdb22f29) (by exact @c0e834b2cc3183713) (by decide) (by decide)

def cfb50a19dff014b4b : Rule (edge cfbff2dcbfdf521ea) :=
  labelled_rule cfbff2dcbfdf521ea c9620313ca8167100 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 4 (by exact @c36c455d8397eec03) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c364b77e764e216cf : Rule (edge c5fdd4ea968c50115) :=
  labelled_rule c5fdd4ea968c50115 c0dc3fb5b27d5451c c20fc357fe67f490b ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @c39f0592887931b73) (by exact @c0e834b2cc3183713) (by decide) (by decide)

def c484df37a617e717a : Rule (edge c5fdd4ea968c50115) :=
  labelled_rule c5fdd4ea968c50115 c9620313ca8167100 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @c36c455d8397eec03) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cb2165c04609e57ba : Rule (edge c0e0c832e3808a737) :=
  labelled_rule c0e0c832e3808a737 c85f9ca39581e588f c318e866e782d32cc ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3]).get
    4 2 (by exact @c48176b4e9ebc1a81) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3180729bba78acd5 : Rule (edge c0e0c832e3808a737) :=
  labelled_rule c0e0c832e3808a737 c1fbf6d32ad0cb882 c20fc357fe67f490b ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1]).get
    2 5 (by exact @cb9ea8b28f7e03af2) (by exact @c0e834b2cc3183713) (by decide) (by decide)

def cb594a0c8dda24986 : Rule (edge c29226e1292f35839) :=
  labelled_rule c29226e1292f35839 c0dc3fb5b27d5451c cedf3f532e55bdb6f ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @c39f0592887931b73) (by exact @c5a33ff8fc5c85b1c) (by decide) (by decide)

theorem ca9c17f7a0c6bbef0 : Universal (edge ce4a5a5184621c090) 24 := by
  intro V _ R ht size
  exact c98f3407b0a5b808b.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c973b829c47d17673 : Universal (edge c1f5fb94cba736e0c) 26 := by
  intro V _ R ht size
  exact c8e33560128c0143b.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c6f627c847a56fa2d : Universal (edge c7825e7aa141c55e7) 28 := by
  intro V _ R ht size
  exact c4343665cddcfefd9.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c986f76e91a5cf9f9 : Universal (edge c14d5d2c6b7060f3e) 30 := by
  intro V _ R ht size
  exact cbe1c19ec4ca955ce.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cfe3f88890ab92a71 : Universal (edge cce583d5e4a072bf9) 32 := by
  intro V _ R ht size
  exact cd6c31c05aeab062e.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def ca28780ff773a6f69 : Rule (edge cc7956937380d8bb7) :=
  labelled_rule cc7956937380d8bb7 c39922b1b82fd3bdd c5d3ece7086089b35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @cc0408e9c402fb505) (by decide) (by decide)

def c1511f11592bccdde : Rule (edge cc7956937380d8bb7) :=
  labelled_rule cc7956937380d8bb7 ce626dbab01b6386f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @cfc391206943aea8b) (by exact @c23283b870e88006f) (by decide) (by decide)

def cac1fb5f87fd7d1e0 : Rule (edge cc7956937380d8bb7) :=
  labelled_rule cc7956937380d8bb7 c333a878e83ea8d96 c9b2ff02428da58ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c4ab3b615f1312168) (by decide) (by decide)

def cb7eb8ad1a2d6f9e7 : Rule (edge c9a8b7a766a9b3d96) :=
  labelled_rule c9a8b7a766a9b3d96 c39922b1b82fd3bdd c4f8ca969f8b3048e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c23201c7552ffed74) (by decide) (by decide)

def cef5a576fb2fc0274 : Rule (edge c33496ccab69c039a) :=
  labelled_rule c33496ccab69c039a c39922b1b82fd3bdd cb0be90afd7de38c6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c7dda298d66cc9dcf) (by decide) (by decide)

theorem ce16744db55a06610 : Universal (edge c052d6f4e540d081b) 13 :=
  combine_pieces c052d6f4e540d081b c649e31816363f340 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @cda8cfbaf5a7bc89b) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c5c4529183d5d4da8 : Universal (edge c938147f8bed3b2a4) 14 :=
  combine_pieces c938147f8bed3b2a4 ce9a9fe1773e586bb c649e31816363f340 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @ce3ccd51c0f0b29af) (by exact @cda8cfbaf5a7bc89b) (by decide) (by decide)

theorem s80cap (r t : ℕ) : s80cost r t≤0 := by
  have core : s80coreCost t≤0 := by unfold s80coreCost; omega
  by_cases enough : 2≤r+2*t+0
  · have fallback : max (s80coreCost t) (2-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s80cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem cda481977ee2ea585 : Universal (edge c7b53e1d3e0816f4a) 10 :=
  combine_pieces c7b53e1d3e0816f4a c9b2ff02428da58ae c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @c4ab3b615f1312168) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce9b2b4a1c41f893e : Rule (edge ce94c0bf139a3cb10) :=
  labelled_rule ce94c0bf139a3cb10 cff40d2ed260918f0 c346205c5638df694 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 8 (by exact @cab3845b0147c9242) (by exact @c53a20569d2f022da) (by decide) (by decide)

theorem c2ad5c421d6e58a5e : Universal (edge c871c97bf664a9eda) 10 :=
  combine_pieces c871c97bf664a9eda c235ddb5fda4db6e5 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @c96391770de80fb56) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce3562b0cf0174b2c : Rule (edge c75a2668947f1a0ea) :=
  labelled_rule c75a2668947f1a0ea c1fbf6d32ad0cb882 c5d3ece7086089b35 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1]).get
    2 6 (by exact @cb9ea8b28f7e03af2) (by exact @cc0408e9c402fb505) (by decide) (by decide)

def cad22c021d6ae8a05 : Rule (edge c75a2668947f1a0ea) :=
  labelled_rule c75a2668947f1a0ea c61c0e340bc2fa168 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4]).get
    5 3 (by exact @c702a2437bd6fe094) (by exact @c23283b870e88006f) (by decide) (by decide)

def c0d03029ea6dbe2a2 : Rule (edge cd4732f15538a08bd) :=
  labelled_rule cd4732f15538a08bd c7f26bb9220e70106 c5d3ece7086089b35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ccc703347109a2ab0) (by exact @cc0408e9c402fb505) (by decide) (by decide)

def c5ff8300de0b71521 : Rule (edge cd4732f15538a08bd) :=
  labelled_rule cd4732f15538a08bd c4038fb9b25c265fd c9b2ff02428da58ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c4ab3b615f1312168) (by decide) (by decide)

theorem s81cap (r t : ℕ) : s81cost r t≤0 := by
  have core : s81coreCost t≤0 := by unfold s81coreCost; omega
  by_cases enough : 2≤r+2*t+0
  · have fallback : max (s81coreCost t) (2-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s81cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem cdabf9e6c89b0c927 : PortOrder.Middle (edge ce5568b230f5978ae) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce5568b230f5978ae) cdbcea6381b09b74b 19 8 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce5568b230f5978ae) (edge c4781a4657d72e7b6) cdbcea6381b09b74b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c36289fd072660588 : Rule (edge ce5568b230f5978ae) :=
  labelled_rule ce5568b230f5978ae cff40d2ed260918f0 c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 10 (by exact @cab3845b0147c9242) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c11d5443d4d3f27c2 : Universal (edge c2a4c29d3230d5c8b) 12 :=
  combine_pieces c2a4c29d3230d5c8b c7418b8638e50187b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 1 (by exact @cbb14a10011d92a8e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c15d7422849d5d4b7 : Universal (edge ceebb0ce537ee3fce) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge ceebb0ce537ee3fce) 24 _ R ht size
  intro U _ R ht size
  exact caaf0c8c4fb384f46.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c10930dfe6b35cd07 : Universal (edge cba75ec42f1c4323b) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cba75ec42f1c4323b) 26 _ R ht size
  intro U _ R ht size
  exact c0020cf5a4a9e339a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb911355224fe719d : Universal (edge c7ddeef77b9c9bfdf) 10 :=
  combine_pieces c7ddeef77b9c9bfdf ce626dbab01b6386f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @cfc391206943aea8b) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce236c48b9d92997b : Rule (edge c22f3550ab643ad1a) :=
  labelled_rule c22f3550ab643ad1a c39922b1b82fd3bdd cbb020daf01315505 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @c437c99f72ec7b96f) (by decide) (by decide)

theorem cfdee2f85a971cda4 : Universal (edge ceab36a1b5b5247bd) 11 :=
  combine_pieces ceab36a1b5b5247bd c39922b1b82fd3bdd ccb016dcb01cc54ac ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @c246e1305b4a1a7eb) (by decide) (by decide)

theorem cdc848ae432f0d5fc : Universal (edge c1fb818b3428957d5) 10 :=
  combine_pieces c1fb818b3428957d5 ccb016dcb01cc54ac ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    7 4 (by exact @c246e1305b4a1a7eb) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c9e1bcb3785514853 : Universal (edge c7ab5dbcb8b854047) 10 :=
  combine_pieces c7ab5dbcb8b854047 ce626dbab01b6386f c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @cfc391206943aea8b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce2ae8802d8978c3e : Rule (edge ca24a3d308bf76cd7) :=
  labelled_rule ca24a3d308bf76cd7 c39922b1b82fd3bdd c12674a1aca7e2807 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @c214734bfa773a838) (by decide) (by decide)

theorem c2998c778f25391ad : Universal (edge cb091f0e96bc65849) 8 :=
  combine_pieces cb091f0e96bc65849 ca62d18ca48b3dfa8 c78febd9713e5c33f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @c0438b30a0b68fe7b) (by exact @ced59253a0d0dcff9) (by decide) (by decide)

def cb276e7cab6c208af : Rule (edge c799d0a2e5ef17f6b) :=
  labelled_rule c799d0a2e5ef17f6b c7f26bb9220e70106 cbb020daf01315505 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ccc703347109a2ab0) (by exact @c437c99f72ec7b96f) (by decide) (by decide)

def cf56762725a77e9fb : Rule (edge cd2e9b6fb3d092c68) :=
  labelled_rule cd2e9b6fb3d092c68 c0b5cf7f34cdb975b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @ce71252f8a17526e0) (by exact @c7227043c9b76d235) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

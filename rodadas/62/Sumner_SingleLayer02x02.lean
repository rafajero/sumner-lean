import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer01x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c860c5f6fd020492f : Universal (edge c84fb1505e4d04528) 14 :=
  combine_pieces c84fb1505e4d04528 cd44f966a45cc99ab c51a0a3267058d98f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    12 7 (by exact @ceb311bbe4db571c9) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem cbc39f6aa3ac995db : PortOrder.Middle (edge cf32c52efb5c20e25) 33 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf32c52efb5c20e25) c14723bfe0675eb86 33 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (17,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf32c52efb5c20e25) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3e678de3c4b872bc : PortOrder.Middle (edge c14e8e26fea08bca6) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c14e8e26fea08bca6) cdbcea6381b09b74b 18 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (6,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,2,false,0), (0,1,true,0), (4,2,true,0), (5,2,true,0), (11,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c14e8e26fea08bca6) (edge c4781a4657d72e7b6) cdbcea6381b09b74b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce095ffa5a7d29ca4 : Rule (edge c14e8e26fea08bca6) :=
  labelled_rule c14e8e26fea08bca6 c506505ea77394bb5 ca394e484feff8d2f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c8c8e71052123d157) (by decide) (by decide)

def c7c33450b9bb42bb7 : Rule (edge c14e8e26fea08bca6) :=
  labelled_rule c14e8e26fea08bca6 cf0e5a0877432669e c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3)]).get
    10 4 (by exact @c961a1b9b6790a2f7) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cf6ccf503819b3a1a : Rule (edge cdf14b4165043bd9d) :=
  labelled_rule cdf14b4165043bd9d c44e08c263e805d09 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @cbeda12f38d7e4faa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3c95e4bab7df3ed0 : Rule (edge cdf14b4165043bd9d) :=
  labelled_rule cdf14b4165043bd9d c5c9b8f5efd202621 c4038fb9b25c265fd ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3)]).get
    8 4 (by exact @ca50dab52ff141f32) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c682bbe0e9c362d82 : PortOrder.Middle (edge cf7b4b187cddf0585) 36 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf7b4b187cddf0585) c63f68e4fceee45b4 36 14 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf7b4b187cddf0585) (edge c4781a4657d72e7b6) c63f68e4fceee45b4 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8ad823e873abe9a0 : Rule (edge c86536681be136e83) :=
  labelled_rule c86536681be136e83 c5c9b8f5efd202621 c23c160a343dda29e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3), .inr (.inl 4)]).get
    8 5 (by exact @ca50dab52ff141f32) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c84434fb3b4808ec5 : Universal (edge c26d46c90d56aa6a7) 13 :=
  combine_pieces c26d46c90d56aa6a7 c264b796e93e2a9b9 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @ca138592ab17ef43e) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c1d0b1777e97a18b7 : PortOrder.Middle (edge cf77ca607f9d2a3b9) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf77ca607f9d2a3b9) c5afc5576b33e8d31 37 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (18,2,true,0), (19,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf77ca607f9d2a3b9) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c600e828d8f7722b9 : Universal (edge c3adb420ef0525533) 13 :=
  LeafCertificates.relabel c3adb420ef0525533 cf675fd5d727e7eac ([1, 2, 3, 4, 0, 5, 6, 7]).get false (by decide) (by decide) (by exact @c84425effa82211d9) (by decide)

def c0b5579dea05ebc67 : Rule (edge ca2fe92346e638599) :=
  labelled_rule ca2fe92346e638599 c5c9b8f5efd202621 c610b7f39ce6e06a1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 6 (by exact @ca50dab52ff141f32) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def ca838f3d283c7b9ca : Rule (edge c0fe28246241df624) :=
  labelled_rule c0fe28246241df624 c318e866e782d32cc c610b7f39ce6e06a1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @cdc2b1b079392c4a9) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c8034e1c7f3015817 : PortOrder.Middle (edge c42047de86a802b57) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c42047de86a802b57) cf0a9827919f10a0b 39 17 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (19,2,true,0), (20,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c42047de86a802b57) (edge c4781a4657d72e7b6) cf0a9827919f10a0b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c5baa90401bce7837 : Rule (edge c131a271f6d404c95) :=
  labelled_rule c131a271f6d404c95 c5c9b8f5efd202621 c8fc51f7eb37c7936 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    8 7 (by exact @ca50dab52ff141f32) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem cc8e6bfce55cea5b3 : PortOrder.Middle (edge cbc821605987204f0) 33 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbc821605987204f0) c14723bfe0675eb86 33 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (16,2,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbc821605987204f0) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd7815528c16dad4d : PortOrder.Middle (edge c5bf7a85470e7dae2) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5bf7a85470e7dae2) cdbcea6381b09b74b 18 6 9 {2}
    [(1,2,true,0), (10,2,true,0), (6,1,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,2,true,0), (0,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5bf7a85470e7dae2) (edge c4781a4657d72e7b6) cdbcea6381b09b74b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c664fd46921e08a79 : Universal (edge c7624864e1dc4a0ec) 12 :=
  combine_pieces c7624864e1dc4a0ec c5f1db9820fb76545 c619b849d39f7c866 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inl 4, .inl 5]).get
    9 6 (by exact @cc0ac9e29f03ff766) (by exact @c1c5bf45b16136865) (by decide) (by decide)

theorem cf733e81921d71fd7 : Universal (edge c5558f43bd6e26bd7) 10 :=
  combine_pieces c5558f43bd6e26bd7 c3ff229ff4fee737b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @ce7a12374f1d9759f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cf4c3ab59767c35f6 : Universal (edge c544777eb603f49ca) 13 :=
  combine_pieces c544777eb603f49ca c146612d0fa55d115 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7]).get
    13 3 (by exact @ccb9831de9f7334f3) (by exact @c23283b870e88006f) (by decide) (by decide)

def c2685a9d6e3bd08df : Rule (edge c13151334f98b1fe8) :=
  labelled_rule c13151334f98b1fe8 ca7ff40f1f079d6ab c333a878e83ea8d96 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @c0e25ec4219eb3351) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cf9128c349402e635 : Universal (edge ce0d6f4434fd4c1a2) 11 :=
  combine_pieces ce0d6f4434fd4c1a2 c8751ee0c1ef07142 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    11 3 (by exact @c88f2e7a342921fa6) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c50e3c3ed0e1ba0a2 : PortOrder.Middle (edge c983fa9c0dff7eefe) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c983fa9c0dff7eefe) c2d5a1d065baed4d5 35 13 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (16,2,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c983fa9c0dff7eefe) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c57016810f77ba082 : PortOrder.Middle (edge cdd8a6c2b4bc49320) 19 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdd8a6c2b4bc49320) c3f45e7ecc6fe1a00 19 6 9 {2}
    [(1,2,true,0), (10,2,true,0), (6,1,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,2,true,0), (3,2,false,0), (0,1,false,0), (4,2,false,0), (5,2,false,0), (12,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdd8a6c2b4bc49320) (edge c4781a4657d72e7b6) c3f45e7ecc6fe1a00 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3ac5645e0ff8fd31 : Universal (edge c553e5488aa6ba941) 13 :=
  combine_pieces c553e5488aa6ba941 cd344c1dcc8319435 c619b849d39f7c866 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @ca5f757df4ddc3b52) (by exact @c1c5bf45b16136865) (by decide) (by decide)

theorem c902996fc30a40908 : Universal (edge c9968f591c875e5e5) 15 :=
  combine_pieces c9968f591c875e5e5 cc8247951e4d45caa c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8]).get
    15 3 (by exact @c74ec41f4a4b003e9) (by exact @c23283b870e88006f) (by decide) (by decide)

def c9bd2dc2da80d4aa6 : Rule (edge cfbcde392ea6227e4) :=
  labelled_rule cfbcde392ea6227e4 ca7ff40f1f079d6ab c4038fb9b25c265fd ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3)]).get
    8 4 (by exact @c0e25ec4219eb3351) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c00fcb6c5654e6848 : Universal (edge cee5cdd75a79d5953) 13 :=
  combine_pieces cee5cdd75a79d5953 c4db1e45658ea882f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @c2080e6c5289906f0) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ca37bf0a98bba4114 : PortOrder.Middle (edge c7ccd9bfd75cee5a8) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7ccd9bfd75cee5a8) c5afc5576b33e8d31 37 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (19,2,true,0), (16,2,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7ccd9bfd75cee5a8) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c03119ac3325117dd : Universal (edge c9e88790e199f7d0e) 13 :=
  LeafCertificates.relabel c9e88790e199f7d0e c264b796e93e2a9b9 ([1, 2, 3, 4, 0, 5, 6, 7]).get false (by decide) (by decide) (by exact @ca138592ab17ef43e) (by decide)

def c8e5ecfdbc6149913 : Rule (edge ce37c9c1d01647fd3) :=
  labelled_rule ce37c9c1d01647fd3 ca7ff40f1f079d6ab c23c160a343dda29e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4)]).get
    8 5 (by exact @c0e25ec4219eb3351) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cbb58da8e3c1e2dd9 : Rule (edge c563b7edbeec68fe2) :=
  labelled_rule c563b7edbeec68fe2 c333a878e83ea8d96 c23c160a343dda29e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c4dd06741cc737541 : Rule (edge ce94d505594324843) :=
  labelled_rule ce94d505594324843 cba44283196c34263 c333a878e83ea8d96 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @c2cabdc2170089089) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s30cap (r t : ℕ) : s30cost r t≤1 := by
  have core : s30coreCost t≤0 := by unfold s30coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s30coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s30cost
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

theorem c16a972b2f30451d7 : PortOrder.Middle (edge c35741875202b3598) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c35741875202b3598) c829039d73d15c036 21 8 11 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c35741875202b3598) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c524262581ee105db : Universal (edge c88dde89fb244511c) 12 :=
  combine_pieces c88dde89fb244511c cf78e8796a35f73e6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @c071465f7a8b97d7f) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cbccbd63f07f4506b : Universal (edge c2a10e47bc930b2e7) 13 :=
  combine_pieces c2a10e47bc930b2e7 c24fcced8f2a8fb0e c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @c0b033d90cc63bfc9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c89b372940d817b90 : Universal (edge c2d09ca67da35b9b7) 11 :=
  combine_pieces c2d09ca67da35b9b7 c24fcced8f2a8fb0e c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @c0b033d90cc63bfc9) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cb2db92fe920e7bfd : Universal (edge c8b278aa75a2d9c56) 13 :=
  combine_pieces c8b278aa75a2d9c56 c24fcced8f2a8fb0e c7f91bc8f23d804c8 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 6 (by exact @c0b033d90cc63bfc9) (by exact @c37689c9c0f4d7144) (by decide) (by decide)

theorem c269ef270b9f2d1d3 : Universal (edge cae77c5f32ce736ce) 13 :=
  combine_pieces cae77c5f32ce736ce c24fcced8f2a8fb0e c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @c0b033d90cc63bfc9) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c5b8c1dfdec1e9f15 : PortOrder.Middle (edge c9c7f36abb847fc5b) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9c7f36abb847fc5b) c4b518ea23682e8d6 31 13 17 {6}
    [(1,6,false,0), (7,6,true,0), (8,6,true,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (15,0,true,0), (16,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9c7f36abb847fc5b) (edge c4781a4657d72e7b6) c4b518ea23682e8d6 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c964ddcd50d4fe906 : Universal (edge ca5d142cc9f8f54b0) 18 :=
  combine_pieces ca5d142cc9f8f54b0 c24fcced8f2a8fb0e c94e1419f57c5c8e4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    11 11 (by exact @c0b033d90cc63bfc9) (by exact @c88596e19210ddeab) (by decide) (by decide)

theorem c6eed5316de261b82 : Universal (edge c4a0df04e3fd216fe) 16 :=
  LeafCertificates.relabel c4a0df04e3fd216fe cc5fdeacce5ebe680 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9]).get true (by decide) (by decide) (by exact @c0d9f7fc88da4ac43) (by decide)

theorem c38d7d9a93f15020c : PortOrder.Middle (edge c332d6b7fb97ef923) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c332d6b7fb97ef923) c9706accb0182f19d 22 8 11 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,false,0), (5,2,false,0), (12,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c332d6b7fb97ef923) (edge c4781a4657d72e7b6) c9706accb0182f19d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccd567f2a55feba9d : Universal (edge c13ee27c2bc0118da) 13 :=
  combine_pieces c13ee27c2bc0118da c0f3766fcf5aaafc3 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    13 3 (by exact @cc7fbac795541b319) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c7dbc01764f1ef405 : Universal (edge cf8a8477beb57096b) 14 :=
  combine_pieces cf8a8477beb57096b c7662d9125a9b8abc c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7]).get
    11 6 (by exact @c819b376f8e09ec25) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def ce116f839ca1549ce : Rule (edge c332d6b7fb97ef923) :=
  labelled_rule c332d6b7fb97ef923 c4038fb9b25c265fd cf78e8796a35f73e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c071465f7a8b97d7f) (by decide) (by decide)

theorem c6d02eb578fcaff92 : PortOrder.Middle (edge c1fb8e50a4d5dc82b) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1fb8e50a4d5dc82b) c4189b782eae49c43 33 14 18 {6}
    [(1,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (16,6,true,0), (15,0,true,0), (17,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1fb8e50a4d5dc82b) (edge c4781a4657d72e7b6) c4189b782eae49c43 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf3d4d809aabcfff0 : PortOrder.Middle (edge c99818d1ff75ac85b) 23 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c99818d1ff75ac85b) c7015ecfb3935383c 23 8 11 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,false,0), (5,2,false,0), (12,2,false,0), (13,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c99818d1ff75ac85b) (edge c4781a4657d72e7b6) c7015ecfb3935383c {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7a861044aa15e342 : Rule (edge ce57c9a5faa334fd4) :=
  labelled_rule ce57c9a5faa334fd4 c0b834e73e7c7248d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c7d8c36b548ff524e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb535850c178e0892 : Rule (edge ce57c9a5faa334fd4) :=
  labelled_rule ce57c9a5faa334fd4 c23c160a343dda29e ca724998f4ebc30ab ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @cb438ffa1de7ecb49) (by decide) (by decide)

def c16968f7906c6b694 : Rule (edge c99818d1ff75ac85b) :=
  labelled_rule c99818d1ff75ac85b c23c160a343dda29e cf78e8796a35f73e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c071465f7a8b97d7f) (by decide) (by decide)

theorem ca0c3762cd11971ae : PortOrder.Middle (edge c49270ba79b3d01c5) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c49270ba79b3d01c5) c2e9eb4440e764183 35 15 19 {6}
    [(1,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (16,6,true,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (17,6,true,0), (15,0,true,0), (18,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c49270ba79b3d01c5) (edge c4781a4657d72e7b6) c2e9eb4440e764183 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c83d23b3564eb8f29 : Universal (edge c07e17431856fc10d) 16 :=
  combine_pieces c07e17431856fc10d c96c41e37559dd2b6 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cbc9e560ed3051062) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c732f201fdb0125fe : Rule (edge c702b98f5daaf9a02) :=
  labelled_rule c702b98f5daaf9a02 c610b7f39ce6e06a1 cf78e8796a35f73e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c071465f7a8b97d7f) (by decide) (by decide)

theorem cc04b6c649439bd79 : PortOrder.Middle (edge c895456ec4661b764) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c895456ec4661b764) c50209477bfdafb88 37 16 20 {6}
    [(1,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (16,6,true,0), (17,6,true,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (18,6,true,0), (15,0,true,0), (19,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c895456ec4661b764) (edge c4781a4657d72e7b6) c50209477bfdafb88 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7c8fe7bf5dd7d7f4 : Rule (edge c149549a256df120b) :=
  labelled_rule c149549a256df120b c8fc51f7eb37c7936 cf78e8796a35f73e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @c071465f7a8b97d7f) (by decide) (by decide)

def c236d2cc547bfb8ae : Rule (edge ca37c15cde96c4db8) :=
  labelled_rule ca37c15cde96c4db8 c8fc51f7eb37c7936 ca724998f4ebc30ab ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 5 (by exact @c9a42a21c55c730d0) (by exact @cb438ffa1de7ecb49) (by decide) (by decide)

theorem ce688c8c45bb76103 : Universal (edge c41bbac28903fe5e9) 14 :=
  combine_pieces c41bbac28903fe5e9 c014a5221047c15a2 c2a02d15745388150 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @cc8b27ec988f3f5f0) (by exact @cc4de1baef3cfa3b5) (by decide) (by decide)

noncomputable def c896c3243e9f10c0f : PortOrder.Rule (edge c94f67ea80fdb0922) :=
  PortOrder.labelled c94f67ea80fdb0922 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c49eacb60d09b1ba6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c49eacb60d09b1ba6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc0fa0c4ba2ae88fa) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c94f67ea80fdb0922.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c49eacb60d09b1ba6 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c435586a876397ba4 : PortOrder.Middle (edge cc2d0c5c074e9a1fa) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc2d0c5c074e9a1fa) c4189b782eae49c43 33 14 18 {6}
    [(1,6,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (0,1,false,0), (2,1,false,0), (10,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (17,6,false,0), (15,0,false,0), (16,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc2d0c5c074e9a1fa) (edge c4781a4657d72e7b6) c4189b782eae49c43 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce5b78253f6eaa3f2 : Universal (edge cccbd120e27151e1b) 12 :=
  combine_pieces cccbd120e27151e1b ca282e1e1c9e3dbd2 c3e2c7fa60d5aaeb4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @cc5ecbedd8b054a9b) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c0569e753e48c9758 : PortOrder.Middle (edge c614cfc68f3872366) 22 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c614cfc68f3872366) c7015ecfb3935383c 22 7 11 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,2,false,0), (11,0,false,0), (12,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c614cfc68f3872366) (edge c4781a4657d72e7b6) c7015ecfb3935383c {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb7eb6a0e0399f196 : Rule (edge c5ce5dc951087cc8d) :=
  labelled_rule c5ce5dc951087cc8d c53cfacb9f363d2cb c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c3d2c948c34660b2c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5aa1a3b8195d1f77 : Rule (edge c5ce5dc951087cc8d) :=
  labelled_rule c5ce5dc951087cc8d c4038fb9b25c265fd c624cec23a12aba71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c30cc34a4d855f2f1) (by decide) (by decide)

theorem ccd90f5e99c03a3a5 : Universal (edge c66361c02a11ce899) 12 :=
  combine_pieces c66361c02a11ce899 cf78e8796a35f73e6 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    12 1 (by exact @c071465f7a8b97d7f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c09865bb2656ca46d : PortOrder.Middle (edge cbbe9cbc310047960) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbbe9cbc310047960) c2e9eb4440e764183 35 15 19 {6}
    [(1,6,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (17,6,false,0), (0,1,false,0), (2,1,false,0), (10,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (18,6,false,0), (15,0,false,0), (16,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbbe9cbc310047960) (edge c4781a4657d72e7b6) c2e9eb4440e764183 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c51a617f274ce3825 : PortOrder.Middle (edge c90386858da001593) 23 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c90386858da001593) c323b110133224134 23 7 11 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,2,false,0), (14,2,false,0), (11,0,false,0), (12,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c90386858da001593) (edge c4781a4657d72e7b6) c323b110133224134 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c5e09fea53c1d9787 : Rule (edge c48950417bd94af79) :=
  labelled_rule c48950417bd94af79 c23c160a343dda29e c66e819babe5e1973 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @c2e8bd8e7033ed314) (by decide) (by decide)

def c0fdc23f931e0084d : Rule (edge cc6c244d77baa9118) :=
  labelled_rule cc6c244d77baa9118 c23c160a343dda29e c624cec23a12aba71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @c30cc34a4d855f2f1) (by decide) (by decide)

theorem c099b04b1babfdc06 : Universal (edge c78968f3564ae1427) 11 :=
  combine_pieces c78968f3564ae1427 c7ee418bb889beef0 c2a02d15745388150 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @cb03968306f208b9c) (by exact @cc4de1baef3cfa3b5) (by decide) (by decide)

theorem c0153268b712b18ea : PortOrder.Middle (edge cefa9fcded9484e30) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cefa9fcded9484e30) c50209477bfdafb88 37 16 20 {6}
    [(1,6,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (17,6,false,0), (18,6,false,0), (0,1,false,0), (2,1,false,0), (10,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (19,6,false,0), (15,0,false,0), (16,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cefa9fcded9484e30) (edge c4781a4657d72e7b6) c50209477bfdafb88 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c98bb135903453d24 : PortOrder.Middle (edge c2d5f937cb7a68968) 22 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2d5f937cb7a68968) c7015ecfb3935383c 22 7 11 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,2,true,0), (13,2,true,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2d5f937cb7a68968) (edge c4781a4657d72e7b6) c7015ecfb3935383c {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3b9e98121469d984 : Rule (edge c07670688523ca919) :=
  labelled_rule c07670688523ca919 c333a878e83ea8d96 c394b89dcfd0e1655 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @cb437d1001207c9e0) (by decide) (by decide)

theorem ca8cc91cba6c44042 : Universal (edge c93b14bb413803bef) 11 :=
  LeafCertificates.relabel c93b14bb413803bef c8751ee0c1ef07142 ([2, 1, 0, 5, 6, 3, 4]).get false (by decide) (by decide) (by exact @c88f2e7a342921fa6) (by decide)

theorem c6406fe855dd45906 : Universal (edge c24d4cc08c467aca8) 15 :=
  combine_pieces c24d4cc08c467aca8 cb73f140a3b2507b2 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @c2d61e62ad561f4c9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c1222e231a23732e4 : Universal (edge cca1f508967164f7c) 12 :=
  combine_pieces cca1f508967164f7c cf78e8796a35f73e6 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @c071465f7a8b97d7f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c074a3348a0976280 : PortOrder.Middle (edge c49afa4eabbd4a0bf) 23 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c49afa4eabbd4a0bf) c323b110133224134 23 7 11 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,2,true,0), (13,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,0,false,0), (14,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c49afa4eabbd4a0bf) (edge c4781a4657d72e7b6) c323b110133224134 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8fe865a8799e8efa : Rule (edge cabf5f69803cdc681) :=
  labelled_rule cabf5f69803cdc681 c4038fb9b25c265fd c81dc28ffaecd895c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c7e6c3cb982081cff) (by decide) (by decide)

def cb6f799f33fc48c3f : Rule (edge cabf5f69803cdc681) :=
  labelled_rule cabf5f69803cdc681 c6dc4abf587ed2606 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @caefb23bdf90d401a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c993dc21b882dfb06 : PortOrder.Middle (edge c470f77310ea1e43d) 16 3 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c470f77310ea1e43d) c3b9f811026f01dd6 16 3 10 {2}
    [(1,2,false,0), (8,2,false,0), (0,1,true,0), (7,0,true,0), (9,2,false,0), (6,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (10,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c470f77310ea1e43d) (edge c4781a4657d72e7b6) c3b9f811026f01dd6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6b6d6c7d525e8a84 : Universal (edge c57d76fca34cb4529) 11 :=
  combine_pieces c57d76fca34cb4529 c2be4a491bcf37cda c2a02d15745388150 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @c3c9adf61a4170915) (by exact @cc4de1baef3cfa3b5) (by decide) (by decide)

def cf5cd1ee9549fb530 : Rule (edge ce638a1573bdc3dd0) :=
  labelled_rule ce638a1573bdc3dd0 c4781a4657d72e7b6 c3518873437dacf80 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c3f29815d59632cf7) (by decide) (by decide)

theorem s31cap (r t : ℕ) : s31cost r t≤1 := by
  have core : s31coreCost t≤0 := by unfold s31coreCost; omega
  by_cases enough : 6≤r+2*t+1
  · have fallback : max (s31coreCost t) (6-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s31cost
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

theorem c5b275e1dd2386f1b : PortOrder.Middle (edge c8d0f2ac01a05a232) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8d0f2ac01a05a232) c829039d73d15c036 20 7 10 {2}
    [(1,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8d0f2ac01a05a232) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c6825b09bdd7e30a4 : Rule (edge c8d0f2ac01a05a232) :=
  labelled_rule c8d0f2ac01a05a232 c506505ea77394bb5 c4d8530e01fd9d800 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c74e2be88838440ef) (by decide) (by decide)

def c7eb292a2ae2b4b2e : Rule (edge c63ab3e7fed651959) :=
  labelled_rule c63ab3e7fed651959 c333a878e83ea8d96 c0e8d4f4507eb3380 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @ca10c7c18e2a7d5d8) (by decide) (by decide)

theorem c46c778720743f6d7 : Universal (edge c4f1ba70635e6fc89) 13 :=
  combine_pieces c4f1ba70635e6fc89 c24fcced8f2a8fb0e cab42cd3792d44b17 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    11 6 (by exact @c0b033d90cc63bfc9) (by exact @c49522fa03184e468) (by decide) (by decide)

theorem c08576f13f58c4d1a : PortOrder.Middle (edge ce5516440903cc9c8) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce5516440903cc9c8) c089e079d809f460f 29 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (15,0,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce5516440903cc9c8) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8245d1ca7f821eb1 : Universal (edge c20e29158fff9c2c5) 17 :=
  combine_pieces c20e29158fff9c2c5 c24fcced8f2a8fb0e c920c1ae73cb5d2dc ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 10 (by exact @c0b033d90cc63bfc9) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

theorem c95b953d406f03aaa : Universal (edge c933c160b0a2cece4) 17 :=
  combine_pieces c933c160b0a2cece4 c5f5b94c6e2d557f1 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 8 (by exact @c50b7112508afef0b) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c4d2dd43c859d446e : PortOrder.Middle (edge c73e37a76cc883430) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c73e37a76cc883430) cdbcea6381b09b74b 19 8 9 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (6,1,false,0), (10,0,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c73e37a76cc883430) (edge c4781a4657d72e7b6) cdbcea6381b09b74b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd8c3f258ff1a6d75 : Rule (edge c73e37a76cc883430) :=
  labelled_rule c73e37a76cc883430 c6e602062218fca44 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c4208200fabb9fb45) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3671b39d7a890131 : Rule (edge c73e37a76cc883430) :=
  labelled_rule c73e37a76cc883430 c333a878e83ea8d96 cced7fa52ed244ef3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c3eba69990323f194) (by decide) (by decide)

theorem cbc394cfef9dee079 : PortOrder.Middle (edge cc8e2c5242b53af5a) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc8e2c5242b53af5a) c26bd0e665c9e5c66 17 7 8 {5}
    [(1,5,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (0,1,false,0), (2,1,false,0), (9,0,true,0), (3,2,false,0), (4,2,false,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc8e2c5242b53af5a) (edge c4781a4657d72e7b6) c26bd0e665c9e5c66 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c65918c02ac697e78 : Universal (edge cf84302e9371dcdba) 10 :=
  combine_pieces cf84302e9371dcdba c39922b1b82fd3bdd cac2e0e272f73c3cd ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @ca81b825583c63518) (by decide) (by decide)

def c12acb10189697022 : Rule (edge cc8e2c5242b53af5a) :=
  labelled_rule cc8e2c5242b53af5a c333a878e83ea8d96 c63135dbd0d8b2e2f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @ce329430a56404e07) (by decide) (by decide)

def cb4afed37df5a9ef2 : Rule (edge c51f0c95b5546d059) :=
  labelled_rule c51f0c95b5546d059 c333a878e83ea8d96 cd28f39cff1c33429 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c15047ceb40015a38) (by decide) (by decide)

theorem caaa67a971b77aaf2 : PortOrder.Middle (edge ce126315e3b7cfae8) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce126315e3b7cfae8) c8f78a10401722df6 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (15,0,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce126315e3b7cfae8) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca1489def32d1f995 : Universal (edge c2d31476f3ce51d4d) 18 :=
  combine_pieces c2d31476f3ce51d4d c24fcced8f2a8fb0e cb4bda92ee48c9303 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    11 11 (by exact @c0b033d90cc63bfc9) (by exact @c1c8113509bdde171) (by decide) (by decide)

theorem c40fc17d18420205c : Universal (edge ce5f35c3ef7e90f8e) 18 :=
  combine_pieces ce5f35c3ef7e90f8e c4bf2f3ef40ac2607 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9]).get
    16 8 (by exact @c0e1b88f2793975ff) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c7ff90c63bf8e6a1b : PortOrder.Middle (edge c235681b3696a225d) 28 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c235681b3696a225d) cfad6b713c539346d 28 11 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (5,1,true,0), (9,0,false,0), (6,5,true,0), (7,5,true,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (8,5,true,0), (14,0,true,0), (4,2,true,0), (15,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c235681b3696a225d) (edge c4781a4657d72e7b6) cfad6b713c539346d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc820256704713dbe : PortOrder.Middle (edge c6c8115a40ef4c6bf) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6c8115a40ef4c6bf) c0d3a03b0b3b358f5 26 10 14 {4}
    [(1,4,false,0), (5,4,true,0), (0,1,true,0), (2,1,true,0), (8,0,false,0), (3,2,true,0), (14,2,true,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (13,0,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6c8115a40ef4c6bf) (edge c4781a4657d72e7b6) c0d3a03b0b3b358f5 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3ca6dcde727c76d5 : Rule (edge c5df0f22fb0e2f28e) :=
  labelled_rule c5df0f22fb0e2f28e c1fb1d3e6d9768e45 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @cd78098950666c752) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce6b200d7a038b988 : Universal (edge cad12ba9fe71f1d1f) 16 :=
  combine_pieces cad12ba9fe71f1d1f c56b9103356ac3d65 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    11 8 (by exact @c80d8b99f1b9607cc) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem ce66a24a14112f782 : PortOrder.Middle (edge cba583fcc36ae7b20) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cba583fcc36ae7b20) c9bc74e3db6e98d6a 24 10 12 {3}
    [(1,3,false,0), (4,3,true,0), (5,3,true,0), (0,1,true,0), (2,1,true,0), (7,0,false,0), (13,2,true,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,0,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cba583fcc36ae7b20) (edge c4781a4657d72e7b6) c9bc74e3db6e98d6a {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c42094452457a515d : PortOrder.Middle (edge c441500452337ed42) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c441500452337ed42) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (15,0,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c441500452337ed42) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce8482ce78cd95ced : PortOrder.Middle (edge c088c7f80a570f5b9) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c088c7f80a570f5b9) c8f78a10401722df6 30 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (5,1,true,0), (9,0,false,0), (6,5,true,0), (7,5,true,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (8,5,true,0), (14,0,true,0), (15,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c088c7f80a570f5b9) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf8efaf04dd0fdff9 : PortOrder.Middle (edge c77f3f7a2c7f7bd83) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c77f3f7a2c7f7bd83) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (15,0,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c77f3f7a2c7f7bd83) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9672b6a7e216a0cc : Rule (edge c2bcec9a3c36cd604) :=
  labelled_rule c2bcec9a3c36cd604 c610b7f39ce6e06a1 cced7fa52ed244ef3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c3eba69990323f194) (by decide) (by decide)

def c645a51cd618d8caa : Rule (edge c177950112456ca6a) :=
  labelled_rule c177950112456ca6a c610b7f39ce6e06a1 ca724998f4ebc30ab ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 5 (by exact @c3ce7e2d578d5b7e1) (by exact @cb438ffa1de7ecb49) (by decide) (by decide)

theorem c7ef38c897609e5d0 : Universal (edge c769cf6be2f717b1f) 12 :=
  combine_pieces c769cf6be2f717b1f c69d8d0d152c89ee5 c2a02d15745388150 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    12 3 (by exact @cc9f72d394a53c4be) (by exact @cc4de1baef3cfa3b5) (by decide) (by decide)

theorem cbf4c8e146f81e23f : PortOrder.Middle (edge c1a519ca8edad9e3a) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1a519ca8edad9e3a) c5afc5576b33e8d31 37 16 19 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (16,2,false,0), (17,2,false,0), (18,2,false,0), (19,2,false,0), (0,1,false,0), (6,1,false,0), (10,0,true,0), (7,6,false,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (8,6,false,0), (9,6,false,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1a519ca8edad9e3a) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1188d85debd97792 : Universal (edge c6c314cb5c745b7a7) 15 :=
  combine_pieces c6c314cb5c745b7a7 c014a5221047c15a2 ca2e9cee8f5e348e0 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 7 (by exact @cc8b27ec988f3f5f0) (by exact @ceb7c54772219242e) (by decide) (by decide)

def cfd68984d3e22bf1a : Rule (edge c44a2e1bf24a6115a) :=
  labelled_rule c44a2e1bf24a6115a c8fc51f7eb37c7936 cced7fa52ed244ef3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @c3eba69990323f194) (by decide) (by decide)

theorem caa46bb4b51d3eae0 : PortOrder.Middle (edge c75ecb4130a7052f0) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c75ecb4130a7052f0) c8f78a10401722df6 31 13 17 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (6,1,false,0), (10,0,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,6,false,0), (15,0,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c75ecb4130a7052f0) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca9eb1802ccb5cc54 : Universal (edge cdd78af3730ba1e2f) 18 :=
  combine_pieces cdd78af3730ba1e2f c24fcced8f2a8fb0e c0ca86cbcbef84922 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    11 11 (by exact @c0b033d90cc63bfc9) (by exact @cc4893e1eaa5a0e0c) (by decide) (by decide)

theorem c2a86ae10534ffab6 : PortOrder.Middle (edge cfe432bdc41034e2a) 28 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfe432bdc41034e2a) cfad6b713c539346d 28 11 15 {2}
    [(1,2,false,0), (15,2,false,0), (0,1,true,0), (5,1,true,0), (9,0,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,0,true,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfe432bdc41034e2a) (edge c4781a4657d72e7b6) cfad6b713c539346d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cac0808dc3594e7f7 : Universal (edge c18a19b75a5104fd3) 16 :=
  combine_pieces c18a19b75a5104fd3 c24fcced8f2a8fb0e c73a906e477b7c259 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 7]).get
    11 9 (by exact @c0b033d90cc63bfc9) (by exact @c6b6582bb8a2b2458) (by decide) (by decide)

theorem ca6ea23e4a8cbbb7c : Universal (edge c3cbc844b0ba688fc) 17 :=
  combine_pieces c3cbc844b0ba688fc c25ceaa8fb88a1662 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    12 8 (by exact @cd0ada93ae29a63b3) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c2d022f281a3909d6 : PortOrder.Middle (edge cb79a20b2e6209850) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb79a20b2e6209850) cff6dfc1af00e942a 26 12 14 {2}
    [(1,2,true,0), (3,2,false,0), (0,1,false,0), (4,1,false,0), (8,0,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,0,false,0), (14,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb79a20b2e6209850) (edge c4781a4657d72e7b6) cff6dfc1af00e942a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c97db55fda3bca76a : Universal (edge c0140b8abb7b67716) 14 :=
  combine_pieces c0140b8abb7b67716 c24fcced8f2a8fb0e cf29e20eacd30ef17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 6]).get
    11 7 (by exact @c0b033d90cc63bfc9) (by exact @c26c8efd88f2d897f) (by decide) (by decide)

theorem c288b771b4bf479d3 : Universal (edge cc08c5106d71d9344) 15 :=
  combine_pieces cc08c5106d71d9344 ce7947ca6cbb01957 c138982dd954a3a49 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 10 (by exact @c6e65cb480d534c6c) (by exact @c2d302d189b329956) (by decide) (by decide)

theorem c528ca5e4953b46c5 : PortOrder.Middle (edge c415f77c51dadb9c8) 24 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c415f77c51dadb9c8) c9bc74e3db6e98d6a 24 9 12 {3}
    [(1,3,false,0), (4,3,true,0), (0,1,true,0), (2,1,true,0), (12,0,true,0), (7,0,false,0), (13,2,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c415f77c51dadb9c8) (edge c4781a4657d72e7b6) c9bc74e3db6e98d6a {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c904465d71bb0ad82 : PortOrder.Middle (edge cb425748fb4890963) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb425748fb4890963) c7e71d2a22cc283b7 15 6 7 {3}
    [(1,3,true,0), (4,3,false,0), (0,1,false,0), (2,1,false,0), (7,0,true,0), (9,2,true,0), (5,3,false,0), (6,3,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb425748fb4890963) (edge c4781a4657d72e7b6) c7e71d2a22cc283b7 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5a0da2a8fd3f823b : Universal (edge ced9c109b423f8c28) 9 :=
  combine_pieces ced9c109b423f8c28 c39922b1b82fd3bdd c521a78301b56f8cf ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @c31abb7c240312d3b) (by decide) (by decide)

def c158045c9a4b640b1 : Rule (edge cb425748fb4890963) :=
  labelled_rule cb425748fb4890963 c506505ea77394bb5 cee53e1a10a384b38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc292bdc042281b3a) (by decide) (by decide)

def c6c34b9349a6845c2 : Rule (edge ca03333474b81e06e) :=
  labelled_rule ca03333474b81e06e c4781a4657d72e7b6 c6acc00da7b81bb71 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @cd06fbaed28e3fe49) (by exact @c4e8010565807208d) (by decide) (by decide)

def c05ba1bc1c103eb11 : Rule (edge ca03333474b81e06e) :=
  labelled_rule ca03333474b81e06e c506505ea77394bb5 c624cec23a12aba71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @c7227043c9b76d235) (by exact @c30cc34a4d855f2f1) (by decide) (by decide)

theorem ceaa120bf97d69350 : PortOrder.Middle (edge cade24f6746b50978) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cade24f6746b50978) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (17,2,false,0), (0,1,false,0), (6,1,false,0), (10,0,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,6,false,0), (15,0,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cade24f6746b50978) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2b70f9fabfceb6ae : PortOrder.Middle (edge cc857e220b6a86ae4) 29 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc857e220b6a86ae4) cf2588bf6310d0df5 29 11 17 {2}
    [(1,2,false,0), (15,2,false,0), (0,1,true,0), (5,1,true,0), (9,0,false,0), (6,5,true,0), (7,5,true,0), (10,9,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (8,5,true,0), (14,0,true,0), (3,2,true,0), (4,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc857e220b6a86ae4) (edge c4781a4657d72e7b6) cf2588bf6310d0df5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c43c90a93b316e25d : PortOrder.Middle (edge c46f56f645c7eaf74) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c46f56f645c7eaf74) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (17,2,false,0), (18,2,false,0), (0,1,false,0), (6,1,false,0), (10,0,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,6,false,0), (15,0,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c46f56f645c7eaf74) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c80ef0759da33824e : Rule (edge ce812bd8408ce6813) :=
  labelled_rule ce812bd8408ce6813 c23c160a343dda29e cee53e1a10a384b38 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @cc292bdc042281b3a) (by decide) (by decide)

theorem c7ca5c39b27d6ed52 : Universal (edge cef3b3b587e146004) 19 :=
  combine_pieces cef3b3b587e146004 c6c1f209b13adc736 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10]).get
    18 8 (by exact @ca222e6b74627f92a) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c69840c975bf45d94 : PortOrder.Middle (edge cc18917a1ad2c5f17) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc18917a1ad2c5f17) c8f78a10401722df6 30 12 17 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (0,1,false,0), (5,1,false,0), (9,0,true,0), (6,5,false,0), (7,5,false,0), (10,9,false,0), (11,10,true,0), (12,10,true,0), (13,10,true,0), (8,5,false,0), (14,0,false,0), (15,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc18917a1ad2c5f17) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c54deab83df322bd3 : PortOrder.Middle (edge c66e66130728a9277) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c66e66130728a9277) c3f45e7ecc6fe1a00 18 8 11 {2}
    [(1,2,false,0), (11,2,false,0), (12,2,false,0), (0,1,true,0), (5,1,true,0), (9,0,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,0,true,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c66e66130728a9277) (edge c4781a4657d72e7b6) c3f45e7ecc6fe1a00 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfd66a7dd8d5c0e0d : Universal (edge c0f7ed1f8e98598bb) 12 :=
  combine_pieces c0f7ed1f8e98598bb c6c3316ce2b838189 ca2e9cee8f5e348e0 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 3, .inl 4]).get
    7 7 (by exact @c86bb281a07ad575a) (by exact @ceb7c54772219242e) (by decide) (by decide)

def c392607ab11faa0e6 : Rule (edge ccdc95d1a65c6f410) :=
  labelled_rule ccdc95d1a65c6f410 c318e866e782d32cc cb1da3767a41f5432 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @c11e4fb82de8ebc33) (by decide) (by decide)

theorem c1f4ac251b1d2692e : PortOrder.Middle (edge cf06e2ede79dd387c) 16 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf06e2ede79dd387c) ce4bfd35b0c7bbd27 16 7 10 {2}
    [(1,2,false,0), (10,2,false,0), (11,2,false,0), (0,1,true,0), (8,0,false,0), (5,1,true,0), (6,5,true,0), (7,5,true,0), (9,0,true,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf06e2ede79dd387c) (edge c4781a4657d72e7b6) ce4bfd35b0c7bbd27 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6565283e68125268 : Universal (edge ce9b910c4573b7f42) 11 :=
  combine_pieces ce9b910c4573b7f42 c6c3316ce2b838189 cac2e0e272f73c3cd ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 3, .inl 4]).get
    7 6 (by exact @c86bb281a07ad575a) (by exact @ca81b825583c63518) (by decide) (by decide)

def c63f4291f4ee91469 : Rule (edge c26115490bd6a5743) :=
  labelled_rule c26115490bd6a5743 c318e866e782d32cc c0e8aafdf62fb351d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @cdc2b1b079392c4a9) (by exact @c42bc452b4048d9cd) (by decide) (by decide)

theorem cccd894d280017c41 : Universal (edge ca2d277adfb1d62e8) 13 :=
  combine_pieces ca2d277adfb1d62e8 c6fb8482666496fd9 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inl 7, .inl 8]).get
    13 1 (by exact @c76f3a6fa1a6ad213) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c46e773812e026fb0 : PortOrder.Middle (edge cda3c8e7c3df8c05d) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge cda3c8e7c3df8c05d) c339339212b9b2450 15 5 7 {2}
    [(1,2,true,0), (9,2,true,0), (10,2,true,0), (0,1,false,0), (7,0,true,0), (3,2,false,0), (5,1,false,0), (6,5,false,0), (8,0,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cda3c8e7c3df8c05d) (edge c4781a4657d72e7b6) c339339212b9b2450 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6b78725e14e5adc1 : Universal (edge cce085569e9ff1978) 10 :=
  combine_pieces cce085569e9ff1978 c6c3316ce2b838189 cd5ad32408cfa7843 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4]).get
    7 5 (by exact @c86bb281a07ad575a) (by exact @c744b4ef0563363d5) (by decide) (by decide)

def cd29f6f2f79fc7c59 : Rule (edge cda3c8e7c3df8c05d) :=
  labelled_rule cda3c8e7c3df8c05d c318e866e782d32cc cbdb6432c453b7d5e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @c2e4c4f93468e275b) (by decide) (by decide)

theorem c9fa9ed95df8a1dcd : PortOrder.Middle (edge c863927c1a0d2aaa2) 13 4 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge c863927c1a0d2aaa2) c8a16b1baf31218ec 13 4 6 {2}
    [(1,2,true,0), (8,2,true,0), (0,1,false,0), (6,0,true,0), (9,2,true,0), (5,1,false,0), (3,2,false,0), (7,0,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c863927c1a0d2aaa2) (edge c4781a4657d72e7b6) c8a16b1baf31218ec {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd8f0b21536ef56d1 : Universal (edge c09bf85249f773039) 9 :=
  combine_pieces c09bf85249f773039 c6c3316ce2b838189 c1cb7c5d648c97669 ([.inr 0, .inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    7 4 (by exact @c86bb281a07ad575a) (by exact @c0f880e7254210ccc) (by decide) (by decide)

def c450aeca576d35b5c : Rule (edge c863927c1a0d2aaa2) :=
  labelled_rule c863927c1a0d2aaa2 c318e866e782d32cc ce58cf47c29d24e11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @cdc2b1b079392c4a9) (by exact @c4858379464fd4c92) (by decide) (by decide)

def c59377c6b5138028a : Rule (edge c863927c1a0d2aaa2) :=
  labelled_rule c863927c1a0d2aaa2 c4781a4657d72e7b6 cfca7f75de8db6186 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 10 (by exact @cd06fbaed28e3fe49) (by exact @ca8ef7f743fae45fe) (by decide) (by decide)

def c7091d2f7936e46dc : Rule (edge c863927c1a0d2aaa2) :=
  labelled_rule c863927c1a0d2aaa2 c506505ea77394bb5 cb13bda1c2a89e701 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c0410d93126922818) (by decide) (by decide)

theorem s32cap (r t : ℕ) : s32cost r t≤0 := by
  have core : s32coreCost t≤0 := by unfold s32coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s32coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s32cost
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

theorem s33cap (r t : ℕ) : s33cost r t≤0 := by
  have core : s33coreCost t≤0 := by unfold s33coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s33coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s33cost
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

theorem cf8ddba5b11cfbc9a : PortOrder.Middle (edge c8dac7523d4a753b5) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8dac7523d4a753b5) c829039d73d15c036 21 9 12 {2}
    [(1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8dac7523d4a753b5) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce0f2619b23ba5642 : Rule (edge cc69edf312c47b698) :=
  labelled_rule cc69edf312c47b698 c506505ea77394bb5 c89a606eb7ff0eb4c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c71c703c376371d85) (by decide) (by decide)

def c393b820e14d09433 : Rule (edge cc69edf312c47b698) :=
  labelled_rule cc69edf312c47b698 cd4adac950b1f5cc1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbe2632b2647e41df : Rule (edge c0b05aa3b96df34d5) :=
  labelled_rule c0b05aa3b96df34d5 c333a878e83ea8d96 cd82401896c73d211 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @c23283b870e88006f) (by exact @c295e24d7df461775) (by decide) (by decide)

theorem c85ee37288291f4e7 : Universal (edge c5e35df0add237a42) 13 :=
  combine_pieces c5e35df0add237a42 c2916e06843d848a1 cab42cd3792d44b17 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    12 6 (by exact @cee51b86b8094a866) (by exact @c49522fa03184e468) (by decide) (by decide)

noncomputable def c5061a9b1cda3aab7 : PortOrder.Rule (edge cd935e10664b5cbe6) :=
  PortOrder.labelled cd935e10664b5cbe6 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd935e10664b5cbe6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cd4adac950b1f5cc1 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5950fdfe6e0e5686 : PortOrder.Rule (edge ce89f01dd01bda8fc) :=
  PortOrder.labelled ce89f01dd01bda8fc (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce89f01dd01bda8fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd4adac950b1f5cc1 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c59b6369749201cb3 : PortOrder.Rule (edge cac319a865cd4b3fb) :=
  PortOrder.labelled cac319a865cd4b3fb (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac319a865cd4b3fb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cd4adac950b1f5cc1 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7f12f1700d53c9d4 : PortOrder.Rule (edge c07004cea76cf85de) :=
  PortOrder.labelled c07004cea76cf85de (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c07004cea76cf85de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cd4adac950b1f5cc1 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdcae2dcbf23d81aa : PortOrder.Rule (edge c2cb8ff2c34435f86) :=
  PortOrder.labelled c2cb8ff2c34435f86 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2cb8ff2c34435f86.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cd4adac950b1f5cc1 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd1bfbb2d763d2073 : PortOrder.Rule (edge ca2ab012814296af5) :=
  PortOrder.labelled ca2ab012814296af5 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2ab012814296af5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cd4adac950b1f5cc1 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c36a751a3d5387e99 : PortOrder.Rule (edge c1031c25fe5f45b4d) :=
  PortOrder.labelled c1031c25fe5f45b4d (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd4adac950b1f5cc1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cd4adac950b1f5cc1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c24cebc0df50c45b4) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1031c25fe5f45b4d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd4adac950b1f5cc1 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8fc4e490a2b2ede6 : PortOrder.Middle (edge c2145639a844fd97b) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2145639a844fd97b) c089e079d809f460f 29 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2145639a844fd97b) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c65f111f55724423c : Universal (edge ce7cb87894e9f74ec) 17 :=
  combine_pieces ce7cb87894e9f74ec c6cfb5d936be5b403 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 8 (by exact @c9a3e35fd995b5842) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem cbe12824e97449ba6 : Universal (edge c2089da57052e630a) 17 :=
  combine_pieces c2089da57052e630a cc12a6fff8999a0b7 c4651e3709bb3fe98 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 10 (by exact @c998b26ae4c401cc9) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c497064bfccccb79b : PortOrder.Middle (edge c68cb637b25de4ff3) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c68cb637b25de4ff3) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c68cb637b25de4ff3) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c75d401b3b9f68667 : Universal (edge cf4eeceb789e5da51) 18 :=
  combine_pieces cf4eeceb789e5da51 c433ff8a55ed93c12 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 8 (by exact @c62386c8c3c783c53) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem c9d4353ba6d616816 : Universal (edge c82ad2d7cbc55d5f1) 18 :=
  combine_pieces c82ad2d7cbc55d5f1 cc12a6fff8999a0b7 c48f59527fbb1b07c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 11 (by exact @c998b26ae4c401cc9) (by exact @c5d3bc5e2735b5d31) (by decide) (by decide)

theorem c8d7f3356d9b5816e : PortOrder.Middle (edge c888aed8e1768119a) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c888aed8e1768119a) c14723bfe0675eb86 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c888aed8e1768119a) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c734a509b3cf11d9f : PortOrder.Middle (edge c7e3c5afb8684fa61) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7e3c5afb8684fa61) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7e3c5afb8684fa61) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1470e4cdf22bff46 : PortOrder.Middle (edge ce3ecf71c2aac6959) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce3ecf71c2aac6959) c5afc5576b33e8d31 37 16 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (18,2,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce3ecf71c2aac6959) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9701fe9511ef25a1 : Universal (edge cbf3e8e553ec6b825) 21 :=
  combine_pieces cbf3e8e553ec6b825 c7fad7dbefe3c57fe c071fb84138de8940 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @c9eedf0a4ded1f39b) (by decide) (by decide)

theorem c5e70c62c5fdc4899 : PortOrder.Middle (edge c41d359ba132bcc9e) 39 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c41d359ba132bcc9e) cf0a9827919f10a0b 39 18 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (18,2,true,0), (19,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (8,6,true,0), (9,6,true,0), (20,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c41d359ba132bcc9e) (edge c4781a4657d72e7b6) cf0a9827919f10a0b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ceb3d95c8084e4c1e : Universal (edge ccd98f39f26f09a81) 22 :=
  combine_pieces ccd98f39f26f09a81 c2173d6f991883e70 c071fb84138de8940 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c7296313d02fa6288) (by exact @c9eedf0a4ded1f39b) (by decide) (by decide)

def cf2cb62879d3ac1e1 : Rule (edge c1ade28b1c8fc1368) :=
  labelled_rule c1ade28b1c8fc1368 cc1e2d10e56b2b395 c0ac2352b3caf5ecb ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    7 8 (by exact @ca3d6560dfc3017c2) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c7f9330e841a70d0a : Universal (edge c66e815cf8b6c642e) 16 :=
  combine_pieces c66e815cf8b6c642e c2173d6f991883e70 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @c7296313d02fa6288) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c6b877313b5bc59bc : PortOrder.Middle (edge cf8dedcbf1f856e09) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf8dedcbf1f856e09) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (5,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf8dedcbf1f856e09) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cea37c32f4fe40991 : Universal (edge c7f4334ea6588381b) 18 :=
  combine_pieces c7f4334ea6588381b cc12a6fff8999a0b7 cdbcc8e02eb4c034f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 11 (by exact @c998b26ae4c401cc9) (by exact @cc18f83f9b43600d2) (by decide) (by decide)

theorem c6c67171be676aac5 : PortOrder.Middle (edge ccb79b217b5ab372b) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccb79b217b5ab372b) c14723bfe0675eb86 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (17,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccb79b217b5ab372b) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c22722db07a7a7569 : PortOrder.Middle (edge ce134da8f0739bac8) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce134da8f0739bac8) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce134da8f0739bac8) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8640950db4a76181 : PortOrder.Middle (edge c99e69d01289e5170) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c99e69d01289e5170) c5afc5576b33e8d31 37 16 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (19,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c99e69d01289e5170) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c89e850b5f0d87294 : Rule (edge c46210527af71971b) :=
  labelled_rule c46210527af71971b cf5b060387b8abfe8 c610b7f39ce6e06a1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    7 6 (by exact @c11f327c7ab03b913) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem ccb6f1ebc6b8b0866 : Universal (edge c940e8277d8381b87) 19 :=
  combine_pieces c940e8277d8381b87 cc511fa904283d54c c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 8 (by exact @c0c4524a8c7e23edf) (by exact @ca50dab52ff141f32) (by decide) (by decide)

noncomputable def c95d3797e07f1a42d : PortOrder.Rule (edge c808292fa740beb1a) :=
  PortOrder.labelled c808292fa740beb1a (PortOrder.four 0 11 2 3) (PortOrder.four 0 13 2 3) (PortOrder.four 0 13 16 14)
    (PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c9eedf0a4ded1f39b) (by exact @cdc2b1b079392c4a9) (by exact @c23283b870e88006f))
    cfa0ac19ba76d374d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c808292fa740beb1a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c333a878e83ea8d96) p)) (cfa0ac19ba76d374d e.1) (cfa0ac19ba76d374d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cefb6c982767886cf : PortOrder.Rule (edge c808292fa740beb1a) :=
  PortOrder.labelled c808292fa740beb1a (PortOrder.four 0 11 2 3) (PortOrder.four 0 13 2 3) (PortOrder.four 0 13 13 16)
    (PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c9eedf0a4ded1f39b) (by exact @cdc2b1b079392c4a9) (by exact @c23283b870e88006f))
    cfa0ac19ba76d374d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c808292fa740beb1a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c333a878e83ea8d96) p)) (cfa0ac19ba76d374d e.1) (cfa0ac19ba76d374d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c795ea1b351398a23 : Universal (edge c490cae01e7646803) 20 :=
  combine_pieces c490cae01e7646803 c1a56d70866fdb227 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @c643d4f81e596ca32) (by exact @ca50dab52ff141f32) (by decide) (by decide)

noncomputable def c2b8bfb3f804d85ae : PortOrder.Rule (edge c4324222dc680f01a) :=
  PortOrder.labelled c4324222dc680f01a (PortOrder.four 0 11 2 4) (PortOrder.four 0 13 2 4) (PortOrder.four 0 13 17 15)
    (PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c4038fb9b25c265fd) (PortOrder.four_bounds c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c4038fb9b25c265fd (by exact @c7227043c9b76d235) (by exact @c9eedf0a4ded1f39b) (by exact @cdc2b1b079392c4a9) (by exact @cc08c759421f57f75))
    cdd99af84612451b6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4324222dc680f01a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c4038fb9b25c265fd) p)) (cdd99af84612451b6 e.1) (cdd99af84612451b6 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb774a547ba0e7310 : PortOrder.Rule (edge c4324222dc680f01a) :=
  PortOrder.labelled c4324222dc680f01a (PortOrder.four 0 11 2 4) (PortOrder.four 0 13 2 4) (PortOrder.four 0 13 13 17)
    (PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c4038fb9b25c265fd) (PortOrder.four_bounds c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c4038fb9b25c265fd (by exact @c7227043c9b76d235) (by exact @c9eedf0a4ded1f39b) (by exact @cdc2b1b079392c4a9) (by exact @cc08c759421f57f75))
    cdd99af84612451b6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4324222dc680f01a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c318e866e782d32cc c4038fb9b25c265fd) p)) (cdd99af84612451b6 e.1) (cdd99af84612451b6 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s34cap (r t : ℕ) : s34cost r t≤0 := by
  have core : s34coreCost t≤0 := by unfold s34coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s34coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s34cost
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

theorem s35cap (r t : ℕ) : s35cost r t≤0 := by
  have core : s35coreCost t≤0 := by unfold s35coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s35coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s35cost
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

theorem c6639a992b7cf4c36 : PortOrder.Middle (edge c982dcffe89ee5711) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c982dcffe89ee5711) cf375d98a90230f20 22 9 12 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c982dcffe89ee5711) (edge c4781a4657d72e7b6) cf375d98a90230f20 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1edee911c93511b5 : Universal (edge cefc703241dd59c99) 13 :=
  combine_pieces cefc703241dd59c99 ce7947ca6cbb01957 c207edc28326b16a0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @c6e65cb480d534c6c) (by exact @c51a63053c3334be2) (by decide) (by decide)

def c811de9e8a04e310e : Rule (edge c982dcffe89ee5711) :=
  labelled_rule c982dcffe89ee5711 c1ee5429682f64333 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9578383ce5541412 : PortOrder.Middle (edge ce790f7197a42181e) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce790f7197a42181e) c28247948f3c66583 24 11 13 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,2,false,0), (7,1,true,0), (12,1,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce790f7197a42181e) (edge c4781a4657d72e7b6) c28247948f3c66583 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6a514bdafc8e04da : Universal (edge cde800c8a85212029) 13 :=
  combine_pieces cde800c8a85212029 c2916e06843d848a1 ccfe9346a89f10f18 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @cee51b86b8094a866) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

theorem c502f8edc374ed73d : Universal (edge ca77da3ba544268c7) 14 :=
  combine_pieces ca77da3ba544268c7 c5ddd5c13f98b8f81 c207edc28326b16a0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @c32a096cfe7a315f3) (by exact @c51a63053c3334be2) (by decide) (by decide)

theorem c2dab983db3a57526 : Universal (edge ca3be9b976bda90c4) 13 :=
  combine_pieces ca3be9b976bda90c4 c2916e06843d848a1 c7f91bc8f23d804c8 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    12 6 (by exact @cee51b86b8094a866) (by exact @c37689c9c0f4d7144) (by decide) (by decide)

noncomputable def cde221c4004f6b893 : PortOrder.Rule (edge c064b18c4081fb0b5) :=
  PortOrder.labelled c064b18c4081fb0b5 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c064b18c4081fb0b5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1ee5429682f64333 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c47c563873a7694ed : PortOrder.Rule (edge c8f065f7b3645997d) :=
  PortOrder.labelled c8f065f7b3645997d (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8f065f7b3645997d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1ee5429682f64333 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0b39dc3a00129969 : PortOrder.Rule (edge cac38c0e6ee933ed2) :=
  PortOrder.labelled cac38c0e6ee933ed2 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac38c0e6ee933ed2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1ee5429682f64333 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb5b2614ed7241fed : PortOrder.Rule (edge c24674f8aa8c5b9df) :=
  PortOrder.labelled c24674f8aa8c5b9df (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c24674f8aa8c5b9df.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1ee5429682f64333 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c305b65d1e2262938 : PortOrder.Rule (edge cbe09d27113865a01) :=
  PortOrder.labelled cbe09d27113865a01 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbe09d27113865a01.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1ee5429682f64333 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2fcb10af911baba8 : PortOrder.Rule (edge cd2c43d9398db73bc) :=
  PortOrder.labelled cd2c43d9398db73bc (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd2c43d9398db73bc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1ee5429682f64333 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce48c15918c757d5b : PortOrder.Rule (edge c6f604ab1a0d25275) :=
  PortOrder.labelled c6f604ab1a0d25275 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6f604ab1a0d25275.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c1ee5429682f64333 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc1f69f8b908fd829 : PortOrder.Rule (edge c95948a23d8b88f52) :=
  PortOrder.labelled c95948a23d8b88f52 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 13 0) (PortOrder.four 0 20 13 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c1ee5429682f64333 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c1ee5429682f64333 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c90691065a4a50364) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c95948a23d8b88f52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c1ee5429682f64333 c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5ef31b0ed94fdf2c : PortOrder.Rule (edge c859c51c0fc0ba3c5) :=
  PortOrder.labelled c859c51c0fc0ba3c5 (PortOrder.four 0 11 3 0) (PortOrder.four 0 13 3 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c071fb84138de8940 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9eedf0a4ded1f39b) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c33550129959ecc92 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c859c51c0fc0ba3c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c071fb84138de8940 c333a878e83ea8d96 c506505ea77394bb5) p)) (c33550129959ecc92 e.1) (c33550129959ecc92 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf8738a513b1fdd27 : PortOrder.Rule (edge c859c51c0fc0ba3c5) :=
  PortOrder.labelled c859c51c0fc0ba3c5 (PortOrder.four 0 11 0 3) (PortOrder.four 0 13 0 3) (PortOrder.four 0 13 0 14)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c506505ea77394bb5 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c506505ea77394bb5 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f))
    c1e6e80b498492650 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c859c51c0fc0ba3c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c506505ea77394bb5 c333a878e83ea8d96) p)) (c1e6e80b498492650 e.1) (c1e6e80b498492650 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c22286495674fc2bc : PortOrder.Middle (edge c98b15649f596483e) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c98b15649f596483e) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (4,2,true,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c98b15649f596483e) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c33722fd374f48bd8 : Universal (edge cbe94862ab972602b) 18 :=
  combine_pieces cbe94862ab972602b cc5fdeacce5ebe680 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 8 (by exact @c0d9f7fc88da4ac43) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem c4e329c96d6b4ea94 : Universal (edge ce47542032ae2d062) 18 :=
  combine_pieces ce47542032ae2d062 cc12a6fff8999a0b7 c6ff3a00a07d5b357 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 11 (by exact @c998b26ae4c401cc9) (by exact @c1e6109e2a7e284a3) (by decide) (by decide)

theorem ca0ecd50aa1e75ec7 : PortOrder.Middle (edge c2156f26585c789a3) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2156f26585c789a3) c14723bfe0675eb86 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2156f26585c789a3) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdb09da785925e162 : PortOrder.Middle (edge cd99272c19d8984c1) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd99272c19d8984c1) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (16,2,true,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd99272c19d8984c1) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c93798b5b25b13e5f : PortOrder.Middle (edge c21e46da64288e29e) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c21e46da64288e29e) c5afc5576b33e8d31 37 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (17,2,true,0), (18,2,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c21e46da64288e29e) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdb942ba7b0ee180f : Universal (edge cba55ea37d000d5f7) 21 :=
  combine_pieces cba55ea37d000d5f7 c7fad7dbefe3c57fe c7f06bc54320bc4a9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @c653077d00159c1f4) (by decide) (by decide)

theorem c79bf4a61a1ca2067 : PortOrder.Middle (edge c757737daa955aa8a) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c757737daa955aa8a) cf0a9827919f10a0b 39 17 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (18,2,true,0), (19,2,true,0), (20,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c757737daa955aa8a) (edge c4781a4657d72e7b6) cf0a9827919f10a0b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8c733381bf115696 : Universal (edge c59e741b52d341c07) 22 :=
  combine_pieces c59e741b52d341c07 c2173d6f991883e70 c7f06bc54320bc4a9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c7296313d02fa6288) (by exact @c653077d00159c1f4) (by decide) (by decide)

theorem c9e79b82350faee90 : PortOrder.Middle (edge c6774589e04945057) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6774589e04945057) c5df335bb6763a733 41 19 22 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (19,2,true,0), (20,2,true,0), (21,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6774589e04945057) (edge c4781a4657d72e7b6) c5df335bb6763a733 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2fc38fd2234308e7 : Universal (edge c546d7d07dec5f6fb) 14 :=
  combine_pieces c546d7d07dec5f6fb cc12a6fff8999a0b7 c51a0a3267058d98f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    12 7 (by exact @c998b26ae4c401cc9) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

noncomputable def cb20cb9a581527bed : PortOrder.Rule (edge c784d9745aa97b1af) :=
  PortOrder.labelled c784d9745aa97b1af (PortOrder.four 0 11 1 3) (PortOrder.four 0 13 1 3) (PortOrder.four 0 13 12 15)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c4781a4657d72e7b6 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c4781a4657d72e7b6 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cd06fbaed28e3fe49) (by exact @c23283b870e88006f))
    cc6563f1840ce6935 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c784d9745aa97b1af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c4781a4657d72e7b6 c333a878e83ea8d96) p)) (cc6563f1840ce6935 e.1) (cc6563f1840ce6935 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1a82b483ddfc25aa : PortOrder.Middle (edge ca7baefac8e32bf24) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca7baefac8e32bf24) c14723bfe0675eb86 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (17,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca7baefac8e32bf24) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca261eea248bb5b74 : PortOrder.Middle (edge c7157c27535ed5e62) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7157c27535ed5e62) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (17,2,true,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7157c27535ed5e62) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c350586682c377e34 : PortOrder.Middle (edge cd78fb3c3064f2916) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd78fb3c3064f2916) c5afc5576b33e8d31 37 16 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (18,2,true,0), (19,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd78fb3c3064f2916) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3e698b175ab7265b : PortOrder.Middle (edge c0b753d1b0ee86daf) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0b753d1b0ee86daf) cf0a9827919f10a0b 39 17 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (15,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (19,2,true,0), (20,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0b753d1b0ee86daf) (edge c4781a4657d72e7b6) cf0a9827919f10a0b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def cb784a4c67cad59a2 : PortOrder.Rule (edge c1b125dcf41ad76cb) :=
  PortOrder.labelled c1b125dcf41ad76cb (PortOrder.four 0 11 2 3) (PortOrder.four 0 13 2 3) (PortOrder.four 0 13 16 14)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cdc2b1b079392c4a9) (by exact @c23283b870e88006f))
    cfa0ac19ba76d374d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1b125dcf41ad76cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c333a878e83ea8d96) p)) (cfa0ac19ba76d374d e.1) (cfa0ac19ba76d374d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c53a5b2a6bac75568 : PortOrder.Rule (edge c1b125dcf41ad76cb) :=
  PortOrder.labelled c1b125dcf41ad76cb (PortOrder.four 0 11 2 3) (PortOrder.four 0 13 2 3) (PortOrder.four 0 13 13 16)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cdc2b1b079392c4a9) (by exact @c23283b870e88006f))
    cfa0ac19ba76d374d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1b125dcf41ad76cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c333a878e83ea8d96) p)) (cfa0ac19ba76d374d e.1) (cfa0ac19ba76d374d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c696b23b310a11031 : PortOrder.Rule (edge c9be8f33fd60cdbfb) :=
  PortOrder.labelled c9be8f33fd60cdbfb (PortOrder.four 0 11 2 4) (PortOrder.four 0 13 2 4) (PortOrder.four 0 13 17 15)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c4038fb9b25c265fd) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c4038fb9b25c265fd (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cdc2b1b079392c4a9) (by exact @cc08c759421f57f75))
    cdd99af84612451b6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9be8f33fd60cdbfb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c4038fb9b25c265fd) p)) (cdd99af84612451b6 e.1) (cdd99af84612451b6 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9ab271d3a1ba7d82 : PortOrder.Rule (edge c9be8f33fd60cdbfb) :=
  PortOrder.labelled c9be8f33fd60cdbfb (PortOrder.four 0 11 2 4) (PortOrder.four 0 13 2 4) (PortOrder.four 0 13 13 17)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c4038fb9b25c265fd) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c4038fb9b25c265fd (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cdc2b1b079392c4a9) (by exact @cc08c759421f57f75))
    cdd99af84612451b6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9be8f33fd60cdbfb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c4038fb9b25c265fd) p)) (cdd99af84612451b6 e.1) (cdd99af84612451b6 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c57aefa2894ad34cd : PortOrder.Rule (edge c06a2b91609a8cedc) :=
  PortOrder.labelled c06a2b91609a8cedc (PortOrder.four 0 11 2 5) (PortOrder.four 0 13 2 5) (PortOrder.four 0 13 18 16)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c23c160a343dda29e) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c23c160a343dda29e (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cdc2b1b079392c4a9) (by exact @c3eac7d81e22cfc6b))
    c5465bd8c8541d77c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c06a2b91609a8cedc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c23c160a343dda29e) p)) (c5465bd8c8541d77c e.1) (c5465bd8c8541d77c e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cda863292dbc8bc08 : PortOrder.Rule (edge c06a2b91609a8cedc) :=
  PortOrder.labelled c06a2b91609a8cedc (PortOrder.four 0 11 2 5) (PortOrder.four 0 13 2 5) (PortOrder.four 0 13 13 18)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c23c160a343dda29e) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c23c160a343dda29e (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @cdc2b1b079392c4a9) (by exact @c3eac7d81e22cfc6b))
    c5465bd8c8541d77c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c06a2b91609a8cedc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c318e866e782d32cc c23c160a343dda29e) p)) (c5465bd8c8541d77c e.1) (c5465bd8c8541d77c e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7b1925adb001b842 : PortOrder.Rule (edge c79b99c447148cd72) :=
  PortOrder.labelled c79b99c447148cd72 (PortOrder.four 0 11 3 3) (PortOrder.four 0 13 3 3) (PortOrder.four 0 13 17 14)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c333a878e83ea8d96 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c333a878e83ea8d96 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @c23283b870e88006f) (by exact @c23283b870e88006f))
    cbe7a74cca3b7305a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79b99c447148cd72.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c333a878e83ea8d96 c333a878e83ea8d96) p)) (cbe7a74cca3b7305a e.1) (cbe7a74cca3b7305a e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1654eabe4c7157b8 : PortOrder.Rule (edge c79b99c447148cd72) :=
  PortOrder.labelled c79b99c447148cd72 (PortOrder.four 0 11 3 3) (PortOrder.four 0 13 3 3) (PortOrder.four 0 13 14 17)
    (PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c333a878e83ea8d96 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 c7f06bc54320bc4a9 c333a878e83ea8d96 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @c653077d00159c1f4) (by exact @c23283b870e88006f) (by exact @c23283b870e88006f))
    cbe7a74cca3b7305a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79b99c447148cd72.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c7f06bc54320bc4a9 c333a878e83ea8d96 c333a878e83ea8d96) p)) (cbe7a74cca3b7305a e.1) (cbe7a74cca3b7305a e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s36cap (r t : ℕ) : s36cost r t≤0 := by
  have core : s36coreCost t≤0 := by unfold s36coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s36coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s36cost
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

theorem c03dd21a942bd0356 : Universal (edge c1fac5cf12c5a8d92) 11 :=
  combine_pieces c1fac5cf12c5a8d92 ce9a9fe1773e586bb c25a34282767cbfc0 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ce3ccd51c0f0b29af) (by exact @cc307894e7ac733c9) (by decide) (by decide)

noncomputable def cb9986459c0cccf20 : PortOrder.Rule (edge c4dfecaf4753da1ed) :=
  PortOrder.labelled c4dfecaf4753da1ed (PortOrder.four 0 2 9 0) (PortOrder.four 0 2 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests c506505ea77394bb5 c1fbf6d32ad0cb882 ca6e8a3614f245724 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c1fbf6d32ad0cb882 ca6e8a3614f245724 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cb9ea8b28f7e03af2) (by exact @c68464053bd157197) (by exact @c7227043c9b76d235))
    c8f3da17460d8978f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4dfecaf4753da1ed.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c1fbf6d32ad0cb882 ca6e8a3614f245724 c506505ea77394bb5) p)) (c8f3da17460d8978f e.1) (c8f3da17460d8978f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c0a4075ecfbec152e : Universal (edge c891e24f3200d51f0) 13 :=
  combine_pieces c891e24f3200d51f0 ce9a9fe1773e586bb caad81c5ebaf68e2e ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @c3da9283b68e3e21e) (by decide) (by decide)

noncomputable def c157772c9d462277a : PortOrder.Rule (edge c3520d49e72c04961) :=
  PortOrder.labelled c3520d49e72c04961 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7cb57a8f2ee1029b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c7cb57a8f2ee1029b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c20f17fc173561d2c) (by exact @c7227043c9b76d235))
    c3e20283ed370671d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3520d49e72c04961.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7cb57a8f2ee1029b c506505ea77394bb5) p)) (c3e20283ed370671d e.1) (c3e20283ed370671d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca48a84d0eb528c87 : PortOrder.Rule (edge c60d1dc23f539567a) :=
  PortOrder.labelled c60d1dc23f539567a (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ce14b7c0c249f01b0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd ce14b7c0c249f01b0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c9997b72a808d16ad) (by exact @c7227043c9b76d235))
    c458018ad5005e214 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c60d1dc23f539567a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ce14b7c0c249f01b0 c506505ea77394bb5) p)) (c458018ad5005e214 e.1) (c458018ad5005e214 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdeddcc4e2f5ca83d : PortOrder.Rule (edge c6e58bf6703caf622) :=
  PortOrder.labelled c6e58bf6703caf622 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c5389f12589978890 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c5389f12589978890 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c5053b1e30e1ee5d9) (by exact @c7227043c9b76d235))
    c6aa4121765a6bb8e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6e58bf6703caf622.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c5389f12589978890 c506505ea77394bb5) p)) (c6aa4121765a6bb8e e.1) (c6aa4121765a6bb8e e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c024e334aad052ef1 : Universal (edge c1ca2987786b6604a) 7 :=
  combine_pieces c1ca2987786b6604a c1fbf6d32ad0cb882 c23c160a343dda29e ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    2 5 (by exact @cb9ea8b28f7e03af2) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c7fddbfce42c5b9d3 : Universal (edge c5b9e715a17270cd2) 16 :=
  combine_pieces c5b9e715a17270cd2 cace278a55e72c207 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @c05e321928f23d297) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem cf82e1b5b71dd1307 : Universal (edge cf9869f9eadcdbe65) 9 :=
  combine_pieces cf9869f9eadcdbe65 c1fbf6d32ad0cb882 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    2 7 (by exact @cb9ea8b28f7e03af2) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c67662f1471f3fe76 : PortOrder.Middle (edge c83628180a25f31f7) 40 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c83628180a25f31f7) c7115ccefc9c1e088 40 18 21 {0}
    [(3,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (18,0,true,0), (2,3,false,0), (1,2,true,0), (4,1,false,0), (8,1,false,0), (5,4,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (6,5,false,0), (7,5,false,0), (19,0,true,0), (20,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c83628180a25f31f7) (edge c4781a4657d72e7b6) c7115ccefc9c1e088 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6ee5b1d799dbfc78 : Universal (edge cd489b6d24dd19f78) 10 :=
  combine_pieces cd489b6d24dd19f78 c1fbf6d32ad0cb882 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    2 8 (by exact @cb9ea8b28f7e03af2) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def c646a70127baf9b30 : Rule (edge cbf52bc829edbf465) :=
  labelled_rule cbf52bc829edbf465 c506505ea77394bb5 cbc1d0e12ece6a446 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ccd290f3070c28204) (by decide) (by decide)

theorem c19cc7a9bef825ecc : PortOrder.Middle (edge cfe389ce76df512f5) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfe389ce76df512f5) c866dbe6ff8fedb57 29 11 16 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,8,true,0), (10,8,true,0), (15,11,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfe389ce76df512f5) (edge c4781a4657d72e7b6) c866dbe6ff8fedb57 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4d04ee2c9f8d0b4f : Universal (edge c0b2bbbad1b2b27e0) 12 :=
  combine_pieces c0b2bbbad1b2b27e0 cc531506281b4af44 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @cdba02a2d3fcc6a33) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c88ad3ce4ed44d831 : Rule (edge c8342a5b5df165946) :=
  labelled_rule c8342a5b5df165946 c506505ea77394bb5 ca81693056254b759 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c8750927018205d7f) (by decide) (by decide)

theorem c02b9aa633ec7424f : PortOrder.Middle (edge c5970e849065a5bfb) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5970e849065a5bfb) cdbccbc9a29336aa9 31 12 17 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,8,true,0), (10,8,true,0), (15,11,false,0), (5,3,true,0), (6,3,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5970e849065a5bfb) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3c5ed87b33848745 : PortOrder.Middle (edge cc10bba66410c14d4) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc10bba66410c14d4) c5fa71c215114e8e9 33 12 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (13,11,false,0), (9,8,true,0), (10,8,true,0), (14,11,false,0), (15,11,false,0), (6,3,true,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc10bba66410c14d4) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca22ed82943ad02bc : Universal (edge c097cd0104c7f7c13) 15 :=
  combine_pieces c097cd0104c7f7c13 ca4aa61a30b4f6492 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @c8cd20e32bd290da7) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c7682880950d16b4f : PortOrder.Middle (edge c8c1d6f3c66d087af) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8c1d6f3c66d087af) c36bd2ea1caec964c 37 15 20 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,8,true,0), (10,8,true,0), (15,11,false,0), (17,3,true,0), (18,3,true,0), (19,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8c1d6f3c66d087af) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc03d11420199e520 : Rule (edge c64046fe089281e2f) :=
  labelled_rule c64046fe089281e2f c8fc51f7eb37c7936 c1fbf6d32ad0cb882 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @c9a42a21c55c730d0) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem cf0e049f1d5cd0e6d : Universal (edge c7dcc26943a5a1345) 14 :=
  combine_pieces c7dcc26943a5a1345 c014a5221047c15a2 c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 1 (by exact @cc8b27ec988f3f5f0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c164c354d4fa8c249 : PortOrder.Middle (edge c16a6cafb3fb3325b) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c16a6cafb3fb3325b) c3183eee3eecbfe85 39 17 21 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,true,0), (10,8,true,0), (18,3,true,0), (19,3,true,0), (20,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c16a6cafb3fb3325b) (edge c4781a4657d72e7b6) c3183eee3eecbfe85 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce2430ba1ec626283 : Rule (edge c51fe8eb05e5fedac) :=
  labelled_rule c51fe8eb05e5fedac c0ac2352b3caf5ecb c1fbf6d32ad0cb882 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @ca55cf2462b51fe6b) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def cd81ffbee6eb3d540 : Rule (edge c0c45fca790d3561d) :=
  labelled_rule c0c45fca790d3561d c0ac2352b3caf5ecb c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @ca55cf2462b51fe6b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c08bc863682dbf83b : PortOrder.Middle (edge c47f4ac6fa3cda6c4) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c47f4ac6fa3cda6c4) cdf9c99c258a9f830 41 19 22 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (19,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,true,0), (10,8,true,0), (20,3,true,0), (21,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c47f4ac6fa3cda6c4) (edge c4781a4657d72e7b6) cdf9c99c258a9f830 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cdb3b72013d4aa30e : Rule (edge c853f10b8127efa22) :=
  labelled_rule c853f10b8127efa22 c24ffee5d32aab04e c1fbf6d32ad0cb882 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 2 (by exact @c60bb4394bdb7f8aa) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def c570eb3aedbbcd4fb : Rule (edge c8d09f03e8ac59138) :=
  labelled_rule c8d09f03e8ac59138 c24ffee5d32aab04e c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 1 (by exact @c60bb4394bdb7f8aa) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c7f68b81d068ccaf6 : PortOrder.Middle (edge c2de7984790cc8f3e) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2de7984790cc8f3e) c9e8a894a7f681bd8 31 13 18 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2de7984790cc8f3e) (edge c4781a4657d72e7b6) c9e8a894a7f681bd8 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca1ad4a3b15a3474e : Universal (edge c475d0101291be9db) 18 :=
  combine_pieces c475d0101291be9db c02cc14c5c84a82ab ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @cc5ba001de1ffd8c8) (by exact @c68464053bd157197) (by decide) (by decide)

theorem c84b56c44e98d0fdb : PortOrder.Middle (edge caafd38a4ee4edf59) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge caafd38a4ee4edf59) ce7bceae58d766e46 33 14 19 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caafd38a4ee4edf59) (edge c4781a4657d72e7b6) ce7bceae58d766e46 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbec87558afc832e2 : Universal (edge c2f71bf8341c4a3b1) 19 :=
  combine_pieces c2f71bf8341c4a3b1 c1803a6f0073c91be ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c18a9bf808aa180b1) (by exact @c68464053bd157197) (by decide) (by decide)

theorem c7d23ed0495c12cee : PortOrder.Middle (edge ca9d27c848901ed99) 20 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca9d27c848901ed99) c05dae9f947781aa8 20 8 13 {3}
    [(2,3,false,0), (11,3,false,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (12,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca9d27c848901ed99) (edge c4781a4657d72e7b6) c05dae9f947781aa8 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c382a30c818577bd2 : Rule (edge c59e728f6f1e00491) :=
  labelled_rule c59e728f6f1e00491 c4038fb9b25c265fd c37a6290a3344089e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @c6decbc4b5520e048) (by decide) (by decide)

def cbd0a0a97c02b689a : Rule (edge c59e728f6f1e00491) :=
  labelled_rule c59e728f6f1e00491 cfb2580ddc7b7e31c c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @ca518bc10d2b143f6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0895007d6e718710 : Universal (edge cf26ba0c2437c34c3) 14 :=
  combine_pieces cf26ba0c2437c34c3 c1803a6f0073c91be ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7]).get
    12 6 (by exact @c18a9bf808aa180b1) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ce7589ab2243a38fc : Universal (edge c07e99a2341da8117) 12 :=
  combine_pieces c07e99a2341da8117 cd2f27f18c7f00692 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    12 1 (by exact @c82267ebfa7a82bbd) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c7378c763464b9f60 : Universal (edge cb4a8165d64f814f5) 15 :=
  combine_pieces cb4a8165d64f814f5 c7588fad7f178b726 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @c746a46b056f6bb43) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem cb7befafbe6861089 : PortOrder.Middle (edge c2d1a31d7ade59762) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2d1a31d7ade59762) ccd2f6eac22fccee3 37 16 21 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (19,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2d1a31d7ade59762) (edge c4781a4657d72e7b6) ccd2f6eac22fccee3 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c4ae6334ba1998328 : Rule (edge cef5e15641f4e91c5) :=
  labelled_rule cef5e15641f4e91c5 c610b7f39ce6e06a1 c5e0879868d54599a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @c3ce7e2d578d5b7e1) (by exact @c2938e228a1d0fad0) (by decide) (by decide)

theorem c96b5e99e80e83109 : Universal (edge c2049cd9cdca243ca) 13 :=
  combine_pieces c2049cd9cdca243ca c7f27ef9b1f26ba5f c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 1 (by exact @c5386fa7250073d7f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cd9c9c2eb196cb6fe : PortOrder.Middle (edge c6a104a79f1334dee) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6a104a79f1334dee) ca567c24ea5331861 39 17 21 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (19,3,false,0), (20,3,false,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6a104a79f1334dee) (edge c4781a4657d72e7b6) ca567c24ea5331861 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

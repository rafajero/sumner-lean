import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer01x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem cfeb8512931fb790d : Universal (edge cc2eba7a9b0b13c56) 12 :=
  combine_pieces cc2eba7a9b0b13c56 ce9a9fe1773e586bb cccf63f9c6254f23a ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @ce3ccd51c0f0b29af) (by exact @c16dbeef4c2d2253e) (by decide) (by decide)

theorem c267b8ebe0c5e89f2 : Universal (edge cfd21d5530251630c) 8 :=
  combine_pieces cfd21d5530251630c c6908af8c87dfe9b6 c61c0e340bc2fa168 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inr 3, .inr 4]).get
    4 5 (by exact @cad6b16d14ebaaee9) (by exact @c702a2437bd6fe094) (by decide) (by decide)

theorem c020b8d053c5c4252 : Universal (edge ca03a1c405761580e) 10 :=
  combine_pieces ca03a1c405761580e ccd5fc972f10e9e6f c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @c6d00bc8e9f395056) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem cc1fd57bc9ebaa58a : Universal (edge cfceb8c5cf8046df2) 11 :=
  combine_pieces cfceb8c5cf8046df2 c5c222a4a1bdc2cc5 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @cb3db5e66d76a9991) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def caa59f7f70065e3dd : Rule (edge ca64d3b95d4ccd371) :=
  labelled_rule ca64d3b95d4ccd371 c506505ea77394bb5 c61d4082b5969a1c0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c3eef0a523e3176b9) (by decide) (by decide)

theorem caae491bf0865a9b3 : Universal (edge c4ab210408f043ec9) 8 :=
  combine_pieces c4ab210408f043ec9 ca62d18ca48b3dfa8 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @c0438b30a0b68fe7b) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cd9f18c753d3c74ee : PortOrder.Middle (edge cc74847346cb5a408) 36 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc74847346cb5a408) cab8b0231d563b825 36 17 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (1,12,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (9,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0), (10,9,true,0), (11,9,true,0), (18,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc74847346cb5a408) (edge c4781a4657d72e7b6) cab8b0231d563b825 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8bb6d7237ed43eab : Universal (edge cfb7868f2e03870eb) 9 :=
  combine_pieces cfb7868f2e03870eb ca62d18ca48b3dfa8 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    4 6 (by exact @c0438b30a0b68fe7b) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem caf472a424ca53f3b : Universal (edge c717f48ff663ed244) 22 :=
  combine_pieces c717f48ff663ed244 c65efccb4bcdfd319 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    22 6 (by exact @c81d90627482e3008) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c6d96380a54fb8d9f : Rule (edge cc74847346cb5a408) :=
  labelled_rule cc74847346cb5a408 c66fe8c4eedcf99b7 ced185cbadceea35b ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @c05e2d8f6662d9e7a) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem cfabd23d6c28b5049 : PortOrder.Middle (edge c190c0b3668904028) 38 18 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c190c0b3668904028) cffdb1b77219d4b6d 38 18 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (18,0,true,0), (1,12,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (9,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (8,4,true,0), (10,9,true,0), (11,9,true,0), (19,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c190c0b3668904028) (edge c4781a4657d72e7b6) cffdb1b77219d4b6d {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c830cbc806a2234f1 : Universal (edge ce6e29ace65e3c509) 10 :=
  combine_pieces ce6e29ace65e3c509 ca62d18ca48b3dfa8 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    4 7 (by exact @c0438b30a0b68fe7b) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem ce4e36765a52c32ba : Universal (edge c5fdef6f94d0085d3) 22 :=
  combine_pieces c5fdef6f94d0085d3 c65efccb4bcdfd319 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    22 7 (by exact @c81d90627482e3008) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def cc893eebf7d14eeaf : Rule (edge c190c0b3668904028) :=
  labelled_rule c190c0b3668904028 c7fad7dbefe3c57fe ced185cbadceea35b ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @c4e779bf0a02d3a83) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem cc2ea7751436e6129 : Universal (edge cacb2343f0bb26b20) 22 :=
  combine_pieces cacb2343f0bb26b20 c65efccb4bcdfd319 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c81d90627482e3008) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def c9a53cc33417f4460 : Rule (edge c9e17c93032be4104) :=
  labelled_rule c9e17c93032be4104 c2173d6f991883e70 ced185cbadceea35b ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem cd209cb030640adc9 : Universal (edge c604d4ced79316c8b) 22 :=
  combine_pieces c604d4ced79316c8b c65efccb4bcdfd319 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @c81d90627482e3008) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def c63e8b079a43c0c70 : Rule (edge c3e2bf66ed6b41059) :=
  labelled_rule c3e2bf66ed6b41059 c506505ea77394bb5 c24ffee5d32aab04e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem c14908997a819c1ed : PortOrder.Middle (edge c78f0621f9a256364) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c78f0621f9a256364) c8d4aa22e0a24a807 29 12 15 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c78f0621f9a256364) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c452d70a31cc2e5ef : Universal (edge c8f63ba9ec8f3cb5a) 16 :=
  combine_pieces c8f63ba9ec8f3cb5a ce626dbab01b6386f cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 9 (by exact @cfc391206943aea8b) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem cf8f67a1ccd881688 : Universal (edge c79bdd819b90a7c34) 17 :=
  combine_pieces c79bdd819b90a7c34 c64c3b569669177af cbcdbc32905eeba56 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @ce0210bc8b73c4767) (by exact @c9ead967d090b4657) (by decide) (by decide)

theorem c9aed7f9fce3b412c : PortOrder.Middle (edge c9041c9e43a6e1d58) 31 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9041c9e43a6e1d58) c867746e526138f54 31 12 16 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9041c9e43a6e1d58) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8357fa6f6aa88d27 : Rule (edge c4d5763c17e694970) :=
  labelled_rule c4d5763c17e694970 c4038fb9b25c265fd ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c0835ae0645d5bfa2 : Rule (edge c4d5763c17e694970) :=
  labelled_rule c4d5763c17e694970 c7f26bb9220e70106 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 2 (by exact @ccc703347109a2ab0) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c70523e28e8ffed26 : Universal (edge c27cf7953dd8b113a) 19 :=
  combine_pieces c27cf7953dd8b113a c64c3b569669177af c9b864fd615b544d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @ce0210bc8b73c4767) (by exact @cf85807a9c359c955) (by decide) (by decide)

theorem c608342568ed782ff : PortOrder.Middle (edge c0069e77c294f2144) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0069e77c294f2144) cf6b3de6690796862 33 13 17 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0069e77c294f2144) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce5fa38e1c8bdcd41 : Rule (edge ca8b6a3cbbdf3cb93) :=
  labelled_rule ca8b6a3cbbdf3cb93 c23c160a343dda29e ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c131fbdfcf954f1d4 : Rule (edge ca8b6a3cbbdf3cb93) :=
  labelled_rule ca8b6a3cbbdf3cb93 c7517c4eb6b9365ab cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 2 (by exact @c33502228f278a7e3) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem cfd9a3760c8210dc2 : Universal (edge c657f805e710e1720) 21 :=
  combine_pieces c657f805e710e1720 c64c3b569669177af c754bb933599995cc ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 12 (by exact @ce0210bc8b73c4767) (by exact @c6c42a963d26568b1) (by decide) (by decide)

def c1711d5ac6d53abf3 : Rule (edge c85f7018ad45943f6) :=
  labelled_rule c85f7018ad45943f6 c7517c4eb6b9365ab ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 20 (by exact @c33502228f278a7e3) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem ceca48e2ab241ba78 : PortOrder.Middle (edge cc5ee497fd534c2d6) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc5ee497fd534c2d6) c6f4c42ad2995fc58 35 15 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc5ee497fd534c2d6) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c0f1db1c259fef19e : Rule (edge c7efa76190f4c6625) :=
  labelled_rule c7efa76190f4c6625 c610b7f39ce6e06a1 ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @c3ce7e2d578d5b7e1) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c53efdbe97cf11858 : Rule (edge c7efa76190f4c6625) :=
  labelled_rule c7efa76190f4c6625 c69d8d0d152c89ee5 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 2 (by exact @cc9f72d394a53c4be) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c156dd59b1d243984 : Universal (edge c83990c90dcdd2d87) 23 :=
  combine_pieces c83990c90dcdd2d87 c64c3b569669177af c31a315bceec507b8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 14 (by exact @ce0210bc8b73c4767) (by exact @cae352701552748f8) (by decide) (by decide)

def ce68fb73bef2e4ca4 : Rule (edge c91080fc8515bc4d8) :=
  labelled_rule c91080fc8515bc4d8 c69d8d0d152c89ee5 ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem cc1a98c65c2f12461 : PortOrder.Middle (edge c5ba27c1b37708a7f) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5ba27c1b37708a7f) cdf0a28acf3bf3a76 37 17 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (8,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (7,3,false,0), (9,8,false,0), (10,8,false,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5ba27c1b37708a7f) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cabe267fb857c740e : Rule (edge ccd7727f233932711) :=
  labelled_rule ccd7727f233932711 c8fc51f7eb37c7936 ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @c9a42a21c55c730d0) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c1e775d7f921b1371 : Rule (edge ccd7727f233932711) :=
  labelled_rule ccd7727f233932711 c014a5221047c15a2 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 2 (by exact @cc8b27ec988f3f5f0) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c4287a9c78bd41d58 : Rule (edge c5f2da4e15b509d7d) :=
  labelled_rule c5f2da4e15b509d7d c8fc51f7eb37c7936 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @c9a42a21c55c730d0) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c17aa5bcaa313ec9b : Rule (edge c5f2da4e15b509d7d) :=
  labelled_rule c5f2da4e15b509d7d c014a5221047c15a2 c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 1 (by exact @cc8b27ec988f3f5f0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cc48e5634a02df74c : Rule (edge c6c15d6f3dc24d823) :=
  labelled_rule c6c15d6f3dc24d823 c014a5221047c15a2 ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

def c2e0e3f16331a9b2c : Rule (edge c6c15d6f3dc24d823) :=
  labelled_rule c6c15d6f3dc24d823 c8fc51f7eb37c7936 c65efccb4bcdfd319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c81d90627482e3008) (by decide) (by decide)

theorem c4bffeeb9fe35dc63 : PortOrder.Middle (edge cd6eab29d18b0e82a) 39 18 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd6eab29d18b0e82a) cc675074238b14520 39 18 19 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (19,12,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd6eab29d18b0e82a) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ca964517afd116976 : Rule (edge c99b0d7f110269003) :=
  labelled_rule c99b0d7f110269003 c0ac2352b3caf5ecb ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 4 (by exact @ca55cf2462b51fe6b) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c531d89ddfd732936 : Universal (edge cc41115d31640a09c) 16 :=
  LeafCertificates.relabel cc41115d31640a09c c2173d6f991883e70 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c7296313d02fa6288) (by decide)

def cf2ff28260de4526b : Rule (edge c317ad1db70535181) :=
  labelled_rule c317ad1db70535181 c0ac2352b3caf5ecb cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @ca55cf2462b51fe6b) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c59a81b041efcfd2d : Rule (edge cd6eab29d18b0e82a) :=
  labelled_rule cd6eab29d18b0e82a c0ac2352b3caf5ecb c65efccb4bcdfd319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c81d90627482e3008) (by decide) (by decide)

def ccfcaac93c29a1825 : Rule (edge c69fb38d1ea3da110) :=
  labelled_rule c69fb38d1ea3da110 c24ffee5d32aab04e cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 2 (by exact @c60bb4394bdb7f8aa) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c849d04c194e28953 : Rule (edge ca7d7b5c7de5c48df) :=
  labelled_rule ca7d7b5c7de5c48df c24ffee5d32aab04e c65efccb4bcdfd319 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @c81d90627482e3008) (by decide) (by decide)

theorem c9310d2c5064632a0 : PortOrder.Middle (edge cae54b5c3108f6363) 31 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cae54b5c3108f6363) cdbccbc9a29336aa9 31 14 17 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,false,0), (8,2,false,0), (0,1,true,0), (9,8,true,0), (10,8,true,0), (11,0,false,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (7,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cae54b5c3108f6363) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c040528547e1d2ca8 : Rule (edge c6a2a73cc69847c07) :=
  labelled_rule c6a2a73cc69847c07 c333a878e83ea8d96 ce2faf9a766b8b1cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    3 4 (by exact @c23283b870e88006f) (by exact @c7e73200665bfb237) (by decide) (by decide)

def cf685097703500793 : Rule (edge c6a2a73cc69847c07) :=
  labelled_rule c6a2a73cc69847c07 cab09b8411fb99fe2 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @c30a81c0e10b8ef08) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c10a94ae25b58d444 : Universal (edge c5d91313342a1573d) 18 :=
  combine_pieces c5d91313342a1573d c64c3b569669177af c42e61edf586c36ee ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 9 (by exact @ce0210bc8b73c4767) (by exact @c11ab24de65d1e436) (by decide) (by decide)

theorem c5a9815b869992c90 : PortOrder.Middle (edge c83a0c51bf1afa694) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c83a0c51bf1afa694) cf6d1568f002a8136 33 15 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,false,0), (8,2,false,0), (0,1,true,0), (9,8,true,0), (11,0,false,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (10,8,true,0), (7,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c83a0c51bf1afa694) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c82a6b9fe74db068c : Rule (edge cbdae09f5d23f3daf) :=
  labelled_rule cbdae09f5d23f3daf c4038fb9b25c265fd ce2faf9a766b8b1cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @c7e73200665bfb237) (by decide) (by decide)

def cc1033c9c324c9613 : Rule (edge cbdae09f5d23f3daf) :=
  labelled_rule cbdae09f5d23f3daf ca282e1e1c9e3dbd2 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @cc5ecbedd8b054a9b) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c0494cbfcffc84b8d : Universal (edge cf675e4f847264ddc) 20 :=
  combine_pieces cf675e4f847264ddc c64c3b569669177af c310b72a808fa5a12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 11 (by exact @ce0210bc8b73c4767) (by exact @c80bea6bbc2f52a85) (by decide) (by decide)

theorem cca3948d5534703e9 : PortOrder.Middle (edge c3b86caad46a1a2ca) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3b86caad46a1a2ca) c05a36d9339086429 35 16 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,false,0), (8,2,false,0), (0,1,true,0), (9,8,true,0), (10,8,true,0), (11,0,false,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (7,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3b86caad46a1a2ca) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb9d845f6e092cb4a : Rule (edge cb437ef57cee460c9) :=
  labelled_rule cb437ef57cee460c9 c23c160a343dda29e ce2faf9a766b8b1cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @c7e73200665bfb237) (by decide) (by decide)

def cc7c5ec556f2e6364 : Rule (edge cb437ef57cee460c9) :=
  labelled_rule cb437ef57cee460c9 c7ee418bb889beef0 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @cb03968306f208b9c) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c0e82928196ef3174 : Universal (edge ce2332fab336e0a93) 23 :=
  combine_pieces ce2332fab336e0a93 c64c3b569669177af c1c9b04fb126f54b5 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 14 (by exact @ce0210bc8b73c4767) (by exact @cd4413e77056e9739) (by decide) (by decide)

def c9c2559b8ebb0aa4a : Rule (edge c3b86caad46a1a2ca) :=
  labelled_rule c3b86caad46a1a2ca c7ee418bb889beef0 ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @cb03968306f208b9c) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem c8786f3db16a17811 : PortOrder.Middle (edge cb003bf7cb1710f54) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb003bf7cb1710f54) cdf0a28acf3bf3a76 37 17 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb003bf7cb1710f54) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c24693ce6baf2f0eb : Rule (edge c82ad8bd9e11363d3) :=
  labelled_rule c82ad8bd9e11363d3 c610b7f39ce6e06a1 ce2faf9a766b8b1cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @c3ce7e2d578d5b7e1) (by exact @c7e73200665bfb237) (by decide) (by decide)

def c41ac1319aebc7a8f : Rule (edge c82ad8bd9e11363d3) :=
  labelled_rule c82ad8bd9e11363d3 c7f27ef9b1f26ba5f cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @c5386fa7250073d7f) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c6c864e950eb91d16 : Rule (edge cfe84d1ea04da0720) :=
  labelled_rule cfe84d1ea04da0720 c610b7f39ce6e06a1 c50c47ec4eaf2916f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @c3ce7e2d578d5b7e1) (by exact @c66696e2a5746efc7) (by decide) (by decide)

def c4950f68eb1211782 : Rule (edge cfe84d1ea04da0720) :=
  labelled_rule cfe84d1ea04da0720 c7f27ef9b1f26ba5f c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 1 (by exact @c5386fa7250073d7f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cf1bebdcabdee6b32 : Rule (edge cb003bf7cb1710f54) :=
  labelled_rule cb003bf7cb1710f54 c7f27ef9b1f26ba5f ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem cd892128fe0479434 : Universal (edge c8568876c05581db9) 22 :=
  combine_pieces c8568876c05581db9 c65efccb4bcdfd319 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c81d90627482e3008) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cb27bea2dbdea46f1 : PortOrder.Middle (edge c96fdc459974ec947) 39 18 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c96fdc459974ec947) cc675074238b14520 39 18 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (19,12,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c96fdc459974ec947) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd53c7232b7cfecec : Rule (edge c9c4d29da06de647b) :=
  labelled_rule c9c4d29da06de647b c8fc51f7eb37c7936 ce2faf9a766b8b1cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @c9a42a21c55c730d0) (by exact @c7e73200665bfb237) (by decide) (by decide)

def ce8ecc05c5c19b5e7 : Rule (edge c950e2680d78b690a) :=
  labelled_rule c950e2680d78b690a c8fc51f7eb37c7936 c4781a4657d72e7b6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c9a736b8fb46bc3ea : Rule (edge c7e19e72c8d6b7248) :=
  labelled_rule c7e19e72c8d6b7248 c8fc51f7eb37c7936 c50c47ec4eaf2916f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 3 (by exact @c9a42a21c55c730d0) (by exact @c66696e2a5746efc7) (by decide) (by decide)

theorem cc0c5f330c7dcc20f : PortOrder.Middle (edge c9fa57db209e5a1d9) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9fa57db209e5a1d9) cf6b3de6690796862 33 15 19 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9fa57db209e5a1d9) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c674701ae4988502f : Rule (edge cfe0eaac91aeb3dd8) :=
  labelled_rule cfe0eaac91aeb3dd8 c333a878e83ea8d96 c5eb790c0a359e931 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c00bf53ba099cc5a6) (by decide) (by decide)

def c168e006d0c08b92c : Rule (edge cfe0eaac91aeb3dd8) :=
  labelled_rule cfe0eaac91aeb3dd8 c52f71ffa3a6dcd08 cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @cbfca1ddaeeb0cd98) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c407ee2405c7b2b62 : Universal (edge c32c1b89d678c3ec1) 21 :=
  combine_pieces c32c1b89d678c3ec1 c64c3b569669177af c85638d6edbb9e72d ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 12 (by exact @ce0210bc8b73c4767) (by exact @c1e45bf5eb5e505dd) (by decide) (by decide)

def c760e925ad936226e : Rule (edge c9fa57db209e5a1d9) :=
  labelled_rule c9fa57db209e5a1d9 c52f71ffa3a6dcd08 ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 20 (by exact @cbfca1ddaeeb0cd98) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem c904756dc18089d45 : PortOrder.Middle (edge c741624b7f30f64c0) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c741624b7f30f64c0) c6f4c42ad2995fc58 35 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (15,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c741624b7f30f64c0) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2750ed9493521691 : Rule (edge ceda454f7bf93fa49) :=
  labelled_rule ceda454f7bf93fa49 c4038fb9b25c265fd c5eb790c0a359e931 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c00bf53ba099cc5a6) (by decide) (by decide)

def c2e58c956d2ef907e : Rule (edge ceda454f7bf93fa49) :=
  labelled_rule ceda454f7bf93fa49 c2be4a491bcf37cda cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @c3c9adf61a4170915) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem cc21e16d226e516d8 : Universal (edge caee3a944155c0239) 24 :=
  combine_pieces caee3a944155c0239 c64c3b569669177af c68516c0079f9991c ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 15 (by exact @ce0210bc8b73c4767) (by exact @c916d74d489969eaa) (by decide) (by decide)

def ce9e5ddd6ea320020 : Rule (edge c741624b7f30f64c0) :=
  labelled_rule c741624b7f30f64c0 c2be4a491bcf37cda ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @c3c9adf61a4170915) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem c29e6630d068271df : PortOrder.Middle (edge c8105f191ed34f140) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8105f191ed34f140) cdf0a28acf3bf3a76 37 17 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8105f191ed34f140) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7656019e9ed13b68 : Rule (edge c0ae37ef04ff5dc83) :=
  labelled_rule c0ae37ef04ff5dc83 c23c160a343dda29e c5eb790c0a359e931 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @c00bf53ba099cc5a6) (by decide) (by decide)

def ca29abeb8ecc08e0d : Rule (edge c0ae37ef04ff5dc83) :=
  labelled_rule c0ae37ef04ff5dc83 c0b149af1820c471a cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @cf7b5129eaf284fbc) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cf99e486112af6ebc : Rule (edge c3ee4f0a90ec480f6) :=
  labelled_rule c3ee4f0a90ec480f6 c23c160a343dda29e c5b727fbeb391d1b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @ce286e3f8a4c58088) (by decide) (by decide)

def c052aedfef9779390 : Rule (edge c8105f191ed34f140) :=
  labelled_rule c8105f191ed34f140 c0b149af1820c471a ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem c549983805b7b1223 : Universal (edge c5673b25d288305bf) 22 :=
  combine_pieces c5673b25d288305bf c65efccb4bcdfd319 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @c81d90627482e3008) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c001ff14da16ab4b0 : PortOrder.Middle (edge c79a0ae21c31226f9) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c79a0ae21c31226f9) c6f4c42ad2995fc58 35 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (7,3,true,0), (9,8,true,0), (10,8,true,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c79a0ae21c31226f9) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2671594262b8607c : Rule (edge c458979d1229cca63) :=
  labelled_rule c458979d1229cca63 c333a878e83ea8d96 c75da4cf3b9d04d9d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @ca9cbab1207f1d0da) (by decide) (by decide)

def c9ac4c874f1485c73 : Rule (edge c215c22f04a64d017) :=
  labelled_rule c215c22f04a64d017 c333a878e83ea8d96 c44ae488a339a02af ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c6db91dd1c4e01146) (by decide) (by decide)

def c4c296a6c47b7a662 : Rule (edge c79a0ae21c31226f9) :=
  labelled_rule c79a0ae21c31226f9 cdc02e8a138f99634 ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @ca56b91a581e8b1a1) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem s0cap (r t : ℕ) : s0cost r t≤0 := by
  have core : s0coreCost t≤0 := by unfold s0coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s0coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s0cost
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

def cf707d02ce91a7307 : Rule (edge c6ab5f2e5bfc47e6b) :=
  labelled_rule c6ab5f2e5bfc47e6b c366448f46e251a0f c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @c8cff768b06400518) (by exact @c23283b870e88006f) (by decide) (by decide)

def c023b6f2395eb7a8c : Rule (edge c46c8b4b81ed3c374) :=
  labelled_rule c46c8b4b81ed3c374 c366448f46e251a0f c318e866e782d32cc ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 2 (by exact @c8cff768b06400518) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cf97d23ce50c8aa78 : Rule (edge cdf84bd73fa936e43) :=
  labelled_rule cdf84bd73fa936e43 c366448f46e251a0f c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 1 (by exact @c8cff768b06400518) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c19b4dd5c12025f72 : Rule (edge cdf84bd73fa936e43) :=
  labelled_rule cdf84bd73fa936e43 cfee68efde3edd3ee c3e2c7fa60d5aaeb4 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    7 6 (by exact @cdfe05334106083d7) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c3536b8198a74100f : PortOrder.Middle (edge ca525f22b3d81e717) 13 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca525f22b3d81e717) c3a4b6d0a7be84390 13 6 8 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca525f22b3d81e717) (edge c4781a4657d72e7b6) c3a4b6d0a7be84390 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9fbdf25531efdc3d : Rule (edge ca525f22b3d81e717) :=
  labelled_rule ca525f22b3d81e717 ccd3011e1eedcd993 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6]).get
    7 1 (by exact @c80a51097c71a9617) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c2b5bcfad4039ad50 : Rule (edge ca525f22b3d81e717) :=
  labelled_rule ca525f22b3d81e717 c506505ea77394bb5 c4d3165d8f67e434b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c91d0390aa50a4736) (by decide) (by decide)

def c1a5c8f62faea5c41 : Rule (edge ceba6991774b89ad7) :=
  labelled_rule ceba6991774b89ad7 ccd3011e1eedcd993 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @c80a51097c71a9617) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb56ce8a2838c3e6e : Rule (edge ceba6991774b89ad7) :=
  labelled_rule ceba6991774b89ad7 ca7041f2c8a3cbc40 c6908af8c87dfe9b6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    6 4 (by exact @c7ef576e8d13563da) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem c496e1138f349daee : Universal (edge c099c7de27e4fd718) 10 :=
  combine_pieces c099c7de27e4fd718 c553b67c107158e2d c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @c2f9d8ef204ba4834) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cf569c6155e9c6943 : Rule (edge c82c042589d150803) :=
  labelled_rule c82c042589d150803 c506505ea77394bb5 c268885c99a142c13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c315f60ccaf713ddd) (by decide) (by decide)

def cad7463ceaad49805 : Rule (edge c31c37b2f9ddbeef9) :=
  labelled_rule c31c37b2f9ddbeef9 c383e005e8275dc53 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3]).get
    4 3 (by exact @cf0dde4db00570c81) (by exact @c23283b870e88006f) (by decide) (by decide)

def cbfdb7ac2c9fa3af6 : Rule (edge c31c37b2f9ddbeef9) :=
  labelled_rule c31c37b2f9ddbeef9 c8a85bc6b166aad13 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2]).get
    3 6 (by exact @c1c5ee0802e87ff1c) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c20e4a2db83058fe4 : Rule (edge c6feb1fcea8047560) :=
  labelled_rule c6feb1fcea8047560 c805514dab86ebca0 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7]).get
    9 6 (by exact @cf2724b11122df1dd) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cd62b9431a50a778f : Rule (edge cdc41437be20fe2d7) :=
  labelled_rule cdc41437be20fe2d7 ccef46bd642a7dd90 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6]).get
    7 6 (by exact @c80f8e8cdc42d3ef9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cd0e54f845025da0a : Universal (edge c5fe69c5c66c72797) 11 :=
  LeafCertificates.relabel c5fe69c5c66c72797 cdc02e8a138f99634 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @ca56b91a581e8b1a1) (by decide)

def c6c99f14c330a5c80 : Rule (edge c6200cfaee516edbf) :=
  labelled_rule c6200cfaee516edbf c506505ea77394bb5 c15005782d876e80c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c4eb2fe246159ecb2) (by decide) (by decide)

def c3fa53d6122c49fa6 : Rule (edge c6200cfaee516edbf) :=
  labelled_rule c6200cfaee516edbf c6908af8c87dfe9b6 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    4 6 (by exact @cad6b16d14ebaaee9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c968cca677dcfb584 : Rule (edge c44b60ebbb807fc8a) :=
  labelled_rule c44b60ebbb807fc8a c506505ea77394bb5 c1a48f1b686abdd7d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c7d34b03f9e30e6e4) (by decide) (by decide)

def c2830cb15fac8fec9 : Rule (edge c44b60ebbb807fc8a) :=
  labelled_rule c44b60ebbb807fc8a c4cc4515291faf45c c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4]).get
    6 6 (by exact @c8ae81825e19911f1) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cc3d0c489906153d0 : PortOrder.Middle (edge cf8c8cf4915297799) 23 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf8c8cf4915297799) cbe2cb749c41b44f3 23 11 15 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (1,2,true,0), (0,1,false,0), (8,1,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,3,true,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf8c8cf4915297799) (edge c4781a4657d72e7b6) cbe2cb749c41b44f3 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc8246749a8c928bd : Universal (edge cef1ba6dc66b9d0e9) 12 :=
  combine_pieces cef1ba6dc66b9d0e9 c47e2d0547d3e2241 c3e2c7fa60d5aaeb4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @ccbba85686712a455) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c374b1b9980b25eed : Universal (edge c870252e8e7e71ec9) 8 :=
  LeafCertificates.relabel c870252e8e7e71ec9 c366448f46e251a0f ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @c8cff768b06400518) (by decide)

def c9d0bbc00abf667de : Rule (edge c7823784e1169c963) :=
  labelled_rule c7823784e1169c963 c787104f1e021caa1 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3]).get
    4 6 (by exact @c37811534caf2bf82) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c4ff69405fb10f771 : Universal (edge c7f2b736bcd9c0cec) 10 :=
  combine_pieces c7f2b736bcd9c0cec c47e2d0547d3e2241 c6908af8c87dfe9b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2]).get
    9 4 (by exact @ccbba85686712a455) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c6baadae4ac795b36 : Rule (edge c7ecf5887b2cac1c7) :=
  labelled_rule c7ecf5887b2cac1c7 c61a612f02b0a291d c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7]).get
    9 6 (by exact @cc4ca54c393a4fdc9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c20c6bf5d9429c928 : PortOrder.Middle (edge cb8322177a4624ee2) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb8322177a4624ee2) ce2547fae6edf3c72 26 12 15 {0}
    [(1,0,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (8,1,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,3,true,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb8322177a4624ee2) (edge c4781a4657d72e7b6) ce2547fae6edf3c72 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc004d0529d2a4ded : Rule (edge cb8322177a4624ee2) :=
  labelled_rule cb8322177a4624ee2 c4ec1157a6664140f c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @cc8a9b671cf9a385c) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cc37b923ca41c30f8 : Rule (edge cec194e6d48db8629) :=
  labelled_rule cec194e6d48db8629 c506505ea77394bb5 cd4bbee10674ae58e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cdf41f31248abcc32) (by decide) (by decide)

def cb1c899828891a8d6 : Rule (edge cec194e6d48db8629) :=
  labelled_rule cec194e6d48db8629 c73b40f3da7f5724d c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @c325193a0b9b86059) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cb76c220823bfb643 : Rule (edge c4e384232a32b601b) :=
  labelled_rule c4e384232a32b601b ce51b0ce0605b4b46 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 6 (by exact @c1057f8b03740d9da) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c30ccc9b4239868bc : PortOrder.Middle (edge c4ad7455594b7c4a7) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4ad7455594b7c4a7) c269a45ba8691d476 22 10 12 {7}
    [(1,7,false,0), (0,1,false,0), (2,1,false,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (13,0,true,0), (8,7,true,0), (9,7,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4ad7455594b7c4a7) (edge c4781a4657d72e7b6) c269a45ba8691d476 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c11d7d94c9f5a5126 : Rule (edge c4ad7455594b7c4a7) :=
  labelled_rule c4ad7455594b7c4a7 ce51b0ce0605b4b46 c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @c1057f8b03740d9da) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c4f4b2af4ff7d2931 : Rule (edge c5b851636421214b4) :=
  labelled_rule c5b851636421214b4 c73b40f3da7f5724d c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @c325193a0b9b86059) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def cf39627873cc00267 : Rule (edge c5b851636421214b4) :=
  labelled_rule c5b851636421214b4 c75b1898cd97c73b4 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 2 (by exact @c07cc31e9cd866b65) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c54943d67319e23a3 : PortOrder.Middle (edge cde454d70ebc04b58) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge cde454d70ebc04b58) c1e8b57eaa40efd15 14 6 7 {3}
    [(1,3,false,0), (0,1,false,0), (5,0,true,0), (6,0,true,0), (7,0,true,0), (8,0,true,0), (2,1,false,0), (4,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cde454d70ebc04b58) (edge c4781a4657d72e7b6) c1e8b57eaa40efd15 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c70d7803bd735ceec : Rule (edge cde454d70ebc04b58) :=
  labelled_rule cde454d70ebc04b58 c506505ea77394bb5 c211d59f30c23d57f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c7e69aaa690b49892) (by decide) (by decide)

def c17218a6dfe7c1105 : Rule (edge cde454d70ebc04b58) :=
  labelled_rule cde454d70ebc04b58 c73b40f3da7f5724d c1fbf6d32ad0cb882 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @c325193a0b9b86059) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def cfac681874f2e3b7f : Rule (edge c762cfb24d5c4a0f4) :=
  labelled_rule c762cfb24d5c4a0f4 c4cc4515291faf45c c1fbf6d32ad0cb882 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4]).get
    6 2 (by exact @c8ae81825e19911f1) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def cd31afaa131603619 : Rule (edge c762cfb24d5c4a0f4) :=
  labelled_rule c762cfb24d5c4a0f4 c1bfffbc6989ed8e9 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @ca97c916f33657259) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb23be51d252c0464 : PortOrder.Middle (edge c7d3857fcdc4f97c9) 20 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7d3857fcdc4f97c9) c88e487b468428362 20 9 12 {7}
    [(1,7,false,0), (0,1,false,0), (2,1,false,0), (10,0,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (11,0,true,0), (12,0,true,0), (8,7,true,0), (9,7,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7d3857fcdc4f97c9) (edge c4781a4657d72e7b6) c88e487b468428362 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cbcf7e2d22d3dd65a : Rule (edge c7d3857fcdc4f97c9) :=
  labelled_rule c7d3857fcdc4f97c9 c67adb43a3ecbafbe c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8]).get
    11 4 (by exact @ca9ef93ae91eea65e) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c6b7944546e987854 : Rule (edge c63aa8836c8c14768) :=
  labelled_rule c63aa8836c8c14768 c506505ea77394bb5 ccca6300e5c5c69a7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c4924387f000d8301) (by decide) (by decide)

def ce5ef0aede1485547 : Rule (edge c63aa8836c8c14768) :=
  labelled_rule c63aa8836c8c14768 c4cc4515291faf45c c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    6 4 (by exact @c8ae81825e19911f1) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def ce6d884e3766542cd : Rule (edge c5697bdab40b3a823) :=
  labelled_rule c5697bdab40b3a823 c506505ea77394bb5 ca5a3b1f6964e64dc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c7556c2d1b9dac0b8) (by decide) (by decide)

def c09968543f0e09f9d : Rule (edge c5697bdab40b3a823) :=
  labelled_rule c5697bdab40b3a823 c787104f1e021caa1 c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 4 (by exact @c37811534caf2bf82) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def cf4d353281b5956b9 : Rule (edge c67d9cdfeeb78e07d) :=
  labelled_rule c67d9cdfeeb78e07d c61a612f02b0a291d c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7]).get
    9 4 (by exact @cc4ca54c393a4fdc9) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def cdcc7b0a481835621 : Rule (edge c7440a67a44f0f4ef) :=
  labelled_rule c7440a67a44f0f4ef c1e665034cd873664 c6908af8c87dfe9b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6]).get
    8 4 (by exact @c5f9e6bbbea052238) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem c402814b0d253a4e4 : PortOrder.Middle (edge c679f5c10ee3c46a4) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c679f5c10ee3c46a4) c280c6de240270da1 28 13 15 {0}
    [(1,0,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (8,1,true,0), (2,1,false,0), (9,8,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (10,8,true,0), (11,8,true,0), (6,3,true,0), (7,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c679f5c10ee3c46a4) (edge c4781a4657d72e7b6) c280c6de240270da1 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c919bcce43d6649cf : Universal (edge c049bc4354009c4b3) 15 :=
  combine_pieces c049bc4354009c4b3 c21d6b4b6e2e72874 c47e2d0547d3e2241 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @c96a43e456a0e89a4) (by exact @ccbba85686712a455) (by decide) (by decide)

theorem cf4f32aaf7a6b6364 : Universal (edge c61c7717b42922b11) 11 :=
  combine_pieces c61c7717b42922b11 cb68b9144b7df1f59 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 5 (by exact @c96cbd331ea4ef735) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c1d9a9542c056da82 : Rule (edge cc83048980265dbeb) :=
  labelled_rule cc83048980265dbeb c478d2d7ffba39726 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @ce0df8079467457e1) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c0b1998e978240ed5 : Rule (edge c543d5f2c46656922) :=
  labelled_rule c543d5f2c46656922 c67f1266d0389573c c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @c5b32524c17597c1a) (by exact @c23283b870e88006f) (by decide) (by decide)

def c278e47292dc5c005 : Rule (edge c543d5f2c46656922) :=
  labelled_rule c543d5f2c46656922 c333a878e83ea8d96 ce9d727a18d356f07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cbee8c4e48e8a5ed5) (by decide) (by decide)

def cd1881a7b985bf462 : Rule (edge c543d5f2c46656922) :=
  labelled_rule c543d5f2c46656922 c39922b1b82fd3bdd ccfe9346a89f10f18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

theorem cdfbcc4dc5bc7838d : Universal (edge c4058fe9fa3f5eeef) 12 :=
  combine_pieces c4058fe9fa3f5eeef cedb8498f95b3d5f6 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 6 (by exact @c9b6a241e05f7eb8d) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c772c505d608890b2 : Rule (edge c289115be5e124671) :=
  labelled_rule c289115be5e124671 c39922b1b82fd3bdd c98ee5b1f634cb4c9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @cd3695ce7d3f15f66) (by decide) (by decide)

def c6cfa3bc6e4570bfe : Rule (edge cc2e8579b4ba3efb7) :=
  labelled_rule cc2e8579b4ba3efb7 c39922b1b82fd3bdd ca7bc7c21df64a2e4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c618d781b38d4758d) (by decide) (by decide)

def ca657b1edab3deb0b : Rule (edge cc30c5fc0fe49aeeb) :=
  labelled_rule cc30c5fc0fe49aeeb c67f1266d0389573c c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3)]).get
    8 4 (by exact @c5b32524c17597c1a) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c5603eecbcc1c7207 : Rule (edge cc30c5fc0fe49aeeb) :=
  labelled_rule cc30c5fc0fe49aeeb c333a878e83ea8d96 ce39ffe278cdf5c90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c1f0ec62fca637b92) (by decide) (by decide)

def cfbb8ac4457ea3132 : Rule (edge cc30c5fc0fe49aeeb) :=
  labelled_rule cc30c5fc0fe49aeeb c39922b1b82fd3bdd c113db37addc48a26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5)]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c8093528725d77c9c) (by decide) (by decide)

theorem c68935ee192f149e1 : PortOrder.Middle (edge c0970c9a083b932bc) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0970c9a083b932bc) cf249ae2b7e775a28 26 10 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (15,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0970c9a083b932bc) (edge c4781a4657d72e7b6) cf249ae2b7e775a28 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c6edaafefc29a1ff2 : Rule (edge c52009381924594f7) :=
  labelled_rule c52009381924594f7 c5653410f4c615d03 c4038fb9b25c265fd ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3)]).get
    7 4 (by exact @c003a3b72ec96ef02) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c477451d2e216477d : Rule (edge c52009381924594f7) :=
  labelled_rule c52009381924594f7 c333a878e83ea8d96 c04eae945e7341ca4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @ce139e66214446db1) (by decide) (by decide)

def cc3c5216df5f65188 : Rule (edge c52009381924594f7) :=
  labelled_rule c52009381924594f7 c39922b1b82fd3bdd ce9a9fe1773e586bb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def ca29e1a4ec768acfb : Rule (edge c0970c9a083b932bc) :=
  labelled_rule c0970c9a083b932bc c39922b1b82fd3bdd c99800dba04a44897 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @cff31f263d2c416e6) (by decide) (by decide)

def c08a1f888fc9f05b5 : Rule (edge c237c5c429f5d6b3f) :=
  labelled_rule c237c5c429f5d6b3f c39922b1b82fd3bdd c14d678227d752826 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c5689e53e620f07d4) (by decide) (by decide)

def c4ae6071e32938d06 : Rule (edge cfa5a357789f8d892) :=
  labelled_rule cfa5a357789f8d892 c39922b1b82fd3bdd ca5bec1138296904f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem ccce290c6ba6aa87d : PortOrder.Middle (edge cd6291b305deb0ff4) 33 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd6291b305deb0ff4) ce1818aa41ecf3b9a 33 14 16 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (0,1,false,0), (8,0,true,0), (12,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd6291b305deb0ff4) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd4d45d78de9612fa : Rule (edge c531d34c058351c05) :=
  labelled_rule c531d34c058351c05 c5653410f4c615d03 c23c160a343dda29e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4)]).get
    7 5 (by exact @c003a3b72ec96ef02) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c747be3d0da3ed5b1 : Rule (edge c531d34c058351c05) :=
  labelled_rule c531d34c058351c05 c333a878e83ea8d96 c34c77c07615c167f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c447d511931adee0e) (by decide) (by decide)

def c4d05de3f105de1f5 : Rule (edge c531d34c058351c05) :=
  labelled_rule c531d34c058351c05 c39922b1b82fd3bdd c21d6b4b6e2e72874 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

def c732dbfaee0c3ea53 : Rule (edge c21da3823cc625f22) :=
  labelled_rule c21da3823cc625f22 c67f1266d0389573c c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3), .inr (.inl 4)]).get
    8 5 (by exact @c5b32524c17597c1a) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def ce7af325a111b97b9 : Rule (edge c21da3823cc625f22) :=
  labelled_rule c21da3823cc625f22 c333a878e83ea8d96 ca3f1085d8f1fb053 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cc9c127fc02313018) (by decide) (by decide)

def cc78bbd69f852bdd9 : Rule (edge c21da3823cc625f22) :=
  labelled_rule c21da3823cc625f22 c39922b1b82fd3bdd c19633ef098dabc79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c612683a61cb115b9) (by decide) (by decide)

theorem cf1bbe35d86dd1155 : PortOrder.Middle (edge cadbfcb15cdaf4be4) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cadbfcb15cdaf4be4) c33e1904fc8f344e5 28 12 14 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (15,7,true,0), (16,7,true,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (12,11,false,0), (3,2,true,0), (4,2,true,0), (13,11,false,0), (14,11,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cadbfcb15cdaf4be4) (edge c4781a4657d72e7b6) c33e1904fc8f344e5 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c79257856e921e584 : Universal (edge c8a6d03f29525f262) 15 :=
  combine_pieces c8a6d03f29525f262 c21d6b4b6e2e72874 cedb8498f95b3d5f6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @c96a43e456a0e89a4) (by exact @c9b6a241e05f7eb8d) (by decide) (by decide)

def cfee73d73a94d2b32 : Rule (edge cc0bb463999ecb45a) :=
  labelled_rule cc0bb463999ecb45a c39922b1b82fd3bdd c39caae397c2c9934 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @ccd8f16fece71c851) (by decide) (by decide)

theorem c3fec1635b579e5ff : Universal (edge c9f1cafa7408dfb38) 12 :=
  combine_pieces c9f1cafa7408dfb38 c21d6b4b6e2e72874 caa9b670edd814cb1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @c96a43e456a0e89a4) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c3310e8ca1ae813d1 : Rule (edge ce1e7bd076606f2f2) :=
  labelled_rule ce1e7bd076606f2f2 ce6349589dc73793d c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @ccfd5fc90d96a6b87) (by exact @c23283b870e88006f) (by decide) (by decide)

def c6482eabc74c94915 : Rule (edge ce637033a59886786) :=
  labelled_rule ce637033a59886786 ce6349589dc73793d c318e866e782d32cc ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @ccfd5fc90d96a6b87) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3e331b6df62fe698 : Rule (edge ce637033a59886786) :=
  labelled_rule ce637033a59886786 c333a878e83ea8d96 cee3c96502aa3d2e4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @cf58f8c6cbc32c1ec) (by decide) (by decide)

def ccf187556f2455db0 : Rule (edge ce637033a59886786) :=
  labelled_rule ce637033a59886786 c39922b1b82fd3bdd c1f233e29c2149a6e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @c989e59834a0227f8) (by decide) (by decide)

theorem cc1ff208d8473b6a3 : PortOrder.Middle (edge ce751b71358eb1230) 25 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce751b71358eb1230) c8dbb585c1cc685be 25 9 12 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,false,0), (0,1,false,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (6,2,false,0), (15,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce751b71358eb1230) (edge c4781a4657d72e7b6) c8dbb585c1cc685be {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c500708fa2c0d9134 : Rule (edge c2a0324987ab9f168) :=
  labelled_rule c2a0324987ab9f168 ca5d6bb71c98a3190 c333a878e83ea8d96 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @cbedee8a6c28e5492) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3626f1976e8ea74d : Rule (edge c2a0324987ab9f168) :=
  labelled_rule c2a0324987ab9f168 c333a878e83ea8d96 ce75d81ef3b194f21 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c21a15633ecf9bde6) (by decide) (by decide)

def c7b15a9760c23b1fa : Rule (edge c2a0324987ab9f168) :=
  labelled_rule c2a0324987ab9f168 c39922b1b82fd3bdd c51a0a3267058d98f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

def c99e7ca06650715d3 : Rule (edge ce751b71358eb1230) :=
  labelled_rule ce751b71358eb1230 c39922b1b82fd3bdd c0a3f7123356e7b85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @cf838c737b65dd255) (by decide) (by decide)

theorem ce462b99b01e1d1f4 : PortOrder.Middle (edge c203dcdafc44b9997) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c203dcdafc44b9997) c93e1a32ffd006546 23 9 11 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,10,false,0), (12,10,false,0), (13,10,false,0), (14,6,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c203dcdafc44b9997) (edge c4781a4657d72e7b6) c93e1a32ffd006546 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c458ad43344c8a0f3 : Rule (edge c203dcdafc44b9997) :=
  labelled_rule c203dcdafc44b9997 c39922b1b82fd3bdd c923fcbf2ce68e9d0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c6481bdf32d24caf0) (by decide) (by decide)

def cafa1d770621ff668 : Rule (edge cb75e4d8c0783277f) :=
  labelled_rule cb75e4d8c0783277f c39922b1b82fd3bdd c60b3a02bdbd89fef ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c3dfc06965dec16b6) (by decide) (by decide)

def c3e70a0524bd91f64 : Rule (edge cbd3cc5fd6c3e5a35) :=
  labelled_rule cbd3cc5fd6c3e5a35 c39922b1b82fd3bdd c511a5ca6a4649665 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c598919fcb9b399c4) (by decide) (by decide)

def cffd8fe5f01150592 : Rule (edge cbd3cc5fd6c3e5a35) :=
  labelled_rule cbd3cc5fd6c3e5a35 c333a878e83ea8d96 c4569a35b38c57727 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c4e72d0e821e69696) (by decide) (by decide)

def cd240d7b5fede0409 : Rule (edge c3dcce8a6c0da4642) :=
  labelled_rule c3dcce8a6c0da4642 c34812bc153685eb6 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3)]).get
    6 4 (by exact @ca0b54bb3ea9f6453) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c3bd610176ed2abf2 : Rule (edge c3dcce8a6c0da4642) :=
  labelled_rule c3dcce8a6c0da4642 ca62d18ca48b3dfa8 c511a5ca6a4649665 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    4 9 (by exact @c0438b30a0b68fe7b) (by exact @c598919fcb9b399c4) (by decide) (by decide)

theorem cf3a3e3588a82706e : PortOrder.Middle (edge c8cc37b33615591f9) 27 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8cc37b33615591f9) cd1db81a32ff86fe5 27 11 14 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (12,11,false,0), (3,2,true,0), (4,2,true,0), (13,11,false,0), (14,11,false,0), (5,2,false,0), (6,2,false,0), (15,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8cc37b33615591f9) (edge c4781a4657d72e7b6) cd1db81a32ff86fe5 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c83e14a4889e75cd7 : Rule (edge c0ea8e52a5bfa5a82) :=
  labelled_rule c0ea8e52a5bfa5a82 ca5d6bb71c98a3190 c4038fb9b25c265fd ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 3)]).get
    7 4 (by exact @cbedee8a6c28e5492) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c55e76bf63bc777b4 : Rule (edge c0ea8e52a5bfa5a82) :=
  labelled_rule c0ea8e52a5bfa5a82 c333a878e83ea8d96 c76b95ea9798f1d77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @caf504c8456b2e142) (by decide) (by decide)

def cd38e5583cbba7b28 : Rule (edge c0ea8e52a5bfa5a82) :=
  labelled_rule c0ea8e52a5bfa5a82 c39922b1b82fd3bdd cb369f3a5b060e1a2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c4728d7666d542efb) (by decide) (by decide)

def c35645f6194ed8418 : Rule (edge c8cc37b33615591f9) :=
  labelled_rule c8cc37b33615591f9 c39922b1b82fd3bdd c69a245bc518720fc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @c7aa7feac9153c4c3) (by decide) (by decide)

theorem c7fce186dd170259c : PortOrder.Middle (edge ccf360c4611c0d2b6) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccf360c4611c0d2b6) cc0de6601d47c69a2 24 10 12 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (11,10,false,0), (3,2,true,0), (4,2,true,0), (12,10,false,0), (13,10,false,0), (15,6,true,0), (5,2,false,0), (14,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccf360c4611c0d2b6) (edge c4781a4657d72e7b6) cc0de6601d47c69a2 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce2870fa23deaf3f9 : Universal (edge cd6034776126980eb) 13 :=
  combine_pieces cd6034776126980eb cb369f3a5b060e1a2 c9e0fb56f4179bd4a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @c4728d7666d542efb) (by exact @c2613efaaccf20418) (by decide) (by decide)

theorem c02019c9e4f12ee1f : PortOrder.Middle (edge c19fc96e0029a3c04) 23 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c19fc96e0029a3c04) c93e1a32ffd006546 23 10 12 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (11,10,false,0), (3,2,true,0), (4,2,true,0), (12,10,false,0), (14,6,true,0), (5,2,false,0), (13,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c19fc96e0029a3c04) (edge c4781a4657d72e7b6) c93e1a32ffd006546 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c95f66ebd77111644 : Rule (edge cca6a4475c7470d6a) :=
  labelled_rule cca6a4475c7470d6a c7a683a3c729b1e65 c4038fb9b25c265fd ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3)]).get
    5 4 (by exact @c9313e14dfd47b9ef) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cd12bc2cc184e7e86 : Rule (edge cca6a4475c7470d6a) :=
  labelled_rule cca6a4475c7470d6a ca62d18ca48b3dfa8 cb369f3a5b060e1a2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @c0438b30a0b68fe7b) (by exact @c4728d7666d542efb) (by decide) (by decide)

theorem c8a829bf25c9d48ef : PortOrder.Middle (edge ca31b558eacfa46cb) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca31b558eacfa46cb) cfd7632991719029c 22 10 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (1,0,true,0), (9,0,false,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,9,false,0), (13,5,true,0), (12,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca31b558eacfa46cb) (edge c4781a4657d72e7b6) cfd7632991719029c {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca3335373f6aa1caf : Universal (edge c5fe7407cc4bd797a) 12 :=
  combine_pieces c5fe7407cc4bd797a cb369f3a5b060e1a2 caa9b670edd814cb1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @c4728d7666d542efb) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem s1cap (r t : ℕ) : s1cost r t≤1 := by
  have core : s1coreCost t≤1 := by unfold s1coreCost; split <;> omega
  by_cases enough : 4≤r+2*t+1
  · have fallback : max (s1coreCost t) (4-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s1cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem cd5ec8708f7a2c3dc : Universal (edge c02f0697c085855b0) 8 :=
  combine_pieces c02f0697c085855b0 ce9d727a18d356f07 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @cbee8c4e48e8a5ed5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c5aa290bde868023a : Universal (edge ce5e10295d9167c12) 9 :=
  combine_pieces ce5e10295d9167c12 c6b93e901acbd27d1 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 2 (by exact @c116491fdb235ff42) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5d4cfe7e6aa97337 : Rule (edge c08d53ae582677b5c) :=
  labelled_rule c08d53ae582677b5c c0b3103d0c9cb4ca6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3]).get
    4 3 (by exact @ca4395e372c1e6fcc) (by exact @c23283b870e88006f) (by decide) (by decide)

def c095592de90358044 : Rule (edge c08d53ae582677b5c) :=
  labelled_rule c08d53ae582677b5c c1fbf6d32ad0cb882 ccfe9346a89f10f18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1]).get
    2 6 (by exact @cb9ea8b28f7e03af2) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

def c5dda5c98c46d6e17 : Rule (edge cf928ea669e1068fe) :=
  labelled_rule cf928ea669e1068fe c6908af8c87dfe9b6 ccfe9346a89f10f18 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2]).get
    4 6 (by exact @cad6b16d14ebaaee9) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

theorem s2cap (r t : ℕ) : s2cost r t≤0 := by
  have core : s2coreCost t≤0 := by unfold s2coreCost; omega
  by_cases enough : 1≤r+2*t+0
  · have fallback : max (s2coreCost t) (1-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s2cost
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 := by omega
    have ht : t=0 := by omega
    rcases hr with rfl|rfl <;> rcases ht with rfl <;> decide

def cf05294674c79e881 : Rule (edge c2658c7c529017485) :=
  labelled_rule c2658c7c529017485 c0c1f1d0a2aa76667 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @c1bbe805a5fc83a1c) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ccd4934797d732cc7 : Rule (edge ce129fb70b128ad66) :=
  labelled_rule ce129fb70b128ad66 cc1cf537898467fa6 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @ce7085bf5e5bbef0b) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c7ea50345a46035e8 : Universal (edge c6dbc86fb67d52fe3) 12 :=
  LeafCertificates.relabel c6dbc86fb67d52fe3 c4569a35b38c57727 ([1, 0, 2, 6, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @c4e72d0e821e69696) (by decide)

theorem c645749a89575280c : Universal (edge c350199eada7b243b) 24 := by
  intro V _ R ht size
  exact c23be6cb1a886a00a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c43117e726183db05 : Universal (edge c2794a974edbb8cfc) 26 := by
  intro V _ R ht size
  exact c2f2eddf33380cd86.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c13339223597f6828 : Universal (edge cdcf8e66381db622b) 28 := by
  intro V _ R ht size
  exact c144f3593bdd0c816.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c9cb16d50f3d8007b : Universal (edge ce1a755a09778b274) 30 := by
  intro V _ R ht size
  exact c243881885d7b37f5.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c79fda9cae26f8235 : Universal (edge cb9bcd5a176701399) 32 := by
  intro V _ R ht size
  exact c93e1639f247eb5e8.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c56117a9161472c6e : Universal (edge c614228d4f4856820) 34 := by
  intro V _ R ht size
  exact c5707a6300ca556cf.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c643beb79cacce374 : Universal (edge c0465587d2fa34738) 36 := by
  intro V _ R ht size
  exact ced7a68caeb482753.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ceaa10362d3b57e52 : Universal (edge c05b01a9054ac4175) 11 :=
  combine_pieces c05b01a9054ac4175 c661d4b856112264e c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3]).get
    7 6 (by exact @ca04e64bfbba4213d) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cad1bbf822a614156 : Rule (edge c1a047f5132597b66) :=
  labelled_rule c1a047f5132597b66 c2252428ccf65410d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @c51b4f0323ce1ddee) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1703b99ca64302ad : Rule (edge c1a047f5132597b66) :=
  labelled_rule c1a047f5132597b66 c93e0c78bc7ac8fbc c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @c0bb9fef86de12a01) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc7932e6843f46077 : Rule (edge cce68eaa859e5a545) :=
  labelled_rule cce68eaa859e5a545 c39922b1b82fd3bdd cdbaec95cdebcc51f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c702e2705e5e0a639) (by decide) (by decide)

def c35a8b42386364513 : Rule (edge c9f7e7f9e735e3969) :=
  labelled_rule c9f7e7f9e735e3969 c8b07f19d6962ac0e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @c026689d8cec821c2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6df36e44849644bf : Rule (edge c9f7e7f9e735e3969) :=
  labelled_rule c9f7e7f9e735e3969 ce7958b67b4d8b11b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @c61f5e214561d07a1) (by exact @c23283b870e88006f) (by decide) (by decide)

def c488f9490c8dacc67 : Rule (edge ced97795a3f6dc122) :=
  labelled_rule ced97795a3f6dc122 c39922b1b82fd3bdd c769e03fdce7bdb20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @caddc81854c14e618) (by decide) (by decide)

theorem c9a1816735132147a : PortOrder.Middle (edge cff13203c316e7799) 27 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff13203c316e7799) cf249ae2b7e775a28 27 10 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (7,0,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (15,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff13203c316e7799) (edge c4781a4657d72e7b6) cf249ae2b7e775a28 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7408dba322883c6b : Rule (edge cd72d28e52a20aaab) :=
  labelled_rule cd72d28e52a20aaab c39922b1b82fd3bdd ca8af8827d71dabdd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c271e96926238dbaa) (by decide) (by decide)

def c637352bf0bfc0f97 : Rule (edge c5d714b0abc185f45) :=
  labelled_rule c5d714b0abc185f45 c39922b1b82fd3bdd c34b0b0aa52b7d55a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c138bc7013e2ca230) (by decide) (by decide)

def ce49c4de581ceaae0 : Rule (edge ce7b2573be2e0d59a) :=
  labelled_rule ce7b2573be2e0d59a c0817f6b87b1c7344 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c4358d3b68ba93fd5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf1181d887fdd9619 : Rule (edge ce7b2573be2e0d59a) :=
  labelled_rule ce7b2573be2e0d59a c93e0c78bc7ac8fbc c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @c0bb9fef86de12a01) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c93af999990dd3056 : Rule (edge c26e0f4fdc17675c5) :=
  labelled_rule c26e0f4fdc17675c5 c39922b1b82fd3bdd c7d11c95d9044be65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c276d0969244e6a7e) (by decide) (by decide)

def caeec8dd3c0d46174 : Rule (edge c3c1a911e867db59a) :=
  labelled_rule c3c1a911e867db59a ce7958b67b4d8b11b c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @c61f5e214561d07a1) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c9283ece4359acdd7 : Rule (edge c3c1a911e867db59a) :=
  labelled_rule c3c1a911e867db59a c506505ea77394bb5 c7d11c95d9044be65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c276d0969244e6a7e) (by decide) (by decide)

theorem c0871eafade17c954 : Universal (edge cd2cce6e319a5514b) 14 :=
  LeafCertificates.relabel cd2cce6e319a5514b c4ec1157a6664140f ([5, 2, 6, 1, 3, 4, 0, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cc8a9b671cf9a385c) (by decide)

def c518f048b9b6c5196 : Rule (edge c886d85d2415a2ab5) :=
  labelled_rule c886d85d2415a2ab5 c39922b1b82fd3bdd c16a1808a9673cda5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @ced8fa59e47687b35) (by decide) (by decide)

theorem ca33c11cae2320680 : PortOrder.Middle (edge cbd70fbecee764dce) 33 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbd70fbecee764dce) ce1818aa41ecf3b9a 33 14 16 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (0,1,false,0), (8,0,true,0), (12,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbd70fbecee764dce) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1e0ab14748a67169 : PortOrder.Middle (edge c812c23afef90f804) 29 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c812c23afef90f804) c33e1904fc8f344e5 29 12 14 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (15,7,true,0), (16,7,true,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (12,11,false,0), (13,11,false,0), (3,2,true,0), (14,11,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c812c23afef90f804) (edge c4781a4657d72e7b6) c33e1904fc8f344e5 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8142be03c88730c4 : Rule (edge c53340658fbe95e10) :=
  labelled_rule c53340658fbe95e10 c39922b1b82fd3bdd ca425809251ef8f42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c68103f3101b5b7fa) (by decide) (by decide)

def c121ab7a903f20439 : Rule (edge cfa5a6737a71bb9de) :=
  labelled_rule cfa5a6737a71bb9de c333a878e83ea8d96 c93e0c78bc7ac8fbc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c0bb9fef86de12a01) (by decide) (by decide)

def ce3db3e8eef03f131 : Rule (edge cfa5a6737a71bb9de) :=
  labelled_rule cfa5a6737a71bb9de c4781a4657d72e7b6 c26f900609ff7471c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @cd06fbaed28e3fe49) (by exact @cbe3a9f1ca7977706) (by decide) (by decide)

theorem c325d77255f0007f6 : Universal (edge c352462ba2b3bfab1) 11 :=
  combine_pieces c352462ba2b3bfab1 c21d6b4b6e2e72874 cce18eddf81fad333 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 5 (by exact @c96a43e456a0e89a4) (by exact @cf97326b1a1177b5e) (by decide) (by decide)

def c11cf99b3e286ab20 : Rule (edge cbdc88c11698f3ac5) :=
  labelled_rule cbdc88c11698f3ac5 c333a878e83ea8d96 c26f900609ff7471c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cbe3a9f1ca7977706) (by decide) (by decide)

def c0b4e8d1fc2fe8e1b : Rule (edge c7b47a90e20921d81) :=
  labelled_rule c7b47a90e20921d81 c318e866e782d32cc c26f900609ff7471c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @cbe3a9f1ca7977706) (by decide) (by decide)

def c8c20981e1b249097 : Rule (edge c7b47a90e20921d81) :=
  labelled_rule c7b47a90e20921d81 c39922b1b82fd3bdd c661d4b856112264e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @ca04e64bfbba4213d) (by decide) (by decide)

theorem cf7a89301fd3df969 : Universal (edge cda52b6b0a9f47604) 17 :=
  combine_pieces cda52b6b0a9f47604 cddd3315624e546a5 c21d6b4b6e2e72874 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 10 (by exact @c30c98f5ba187b9f9) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

theorem c45aaf8e38d5de5d1 : Universal (edge c5a09098829669310) 14 :=
  combine_pieces c5a09098829669310 cddd3315624e546a5 c51a0a3267058d98f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 7 (by exact @c30c98f5ba187b9f9) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem c0950e79445e16c6d : PortOrder.Middle (edge cc53918ef55ab3b09) 25 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc53918ef55ab3b09) c8dbb585c1cc685be 25 9 12 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,0,false,0), (13,12,false,0), (14,12,false,0), (7,2,false,0), (15,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc53918ef55ab3b09) (edge c4781a4657d72e7b6) c8dbb585c1cc685be {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cea113f6dd51e3ccc : Rule (edge c13f07c0420da3107) :=
  labelled_rule c13f07c0420da3107 c34812bc153685eb6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @ca0b54bb3ea9f6453) (by exact @c23283b870e88006f) (by decide) (by decide)

def c35acce48a5969d5d : Rule (edge c13f07c0420da3107) :=
  labelled_rule c13f07c0420da3107 ca62d18ca48b3dfa8 cd2f2a93e55e66069 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    4 7 (by exact @c0438b30a0b68fe7b) (by exact @c3b0b80730c23dedc) (by decide) (by decide)

def c3995f9f62b094e4d : Rule (edge c63a9fdf2d8424a7a) :=
  labelled_rule c63a9fdf2d8424a7a c7a683a3c729b1e65 c333a878e83ea8d96 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @c9313e14dfd47b9ef) (by exact @c23283b870e88006f) (by decide) (by decide)

def c51f90dbeea2dba3e : Rule (edge c63a9fdf2d8424a7a) :=
  labelled_rule c63a9fdf2d8424a7a ca62d18ca48b3dfa8 c51a0a3267058d98f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    4 7 (by exact @c0438b30a0b68fe7b) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem cf8706bb769892252 : PortOrder.Middle (edge c9da612cf2d1daec7) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9da612cf2d1daec7) c3f45e7ecc6fe1a00 19 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9da612cf2d1daec7) (edge c4781a4657d72e7b6) c3f45e7ecc6fe1a00 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce8a1fa9142722bd2 : Universal (edge ce7a7e48eda7928e0) 15 :=
  combine_pieces ce7a7e48eda7928e0 ce75d81ef3b194f21 c7af2a3024c59d00c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 9 (by exact @c21a15633ecf9bde6) (by exact @c24dec78292ceb431) (by decide) (by decide)

theorem c3a7505fbb2139a53 : Universal (edge c331bfce39162b8c6) 10 :=
  combine_pieces c331bfce39162b8c6 c3ff6f20edbdc4c73 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @c593b3c80f7d010a7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c3f2c00a2d1fa40d9 : PortOrder.Middle (edge ca389349b30294eab) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca389349b30294eab) c323b110133224134 23 9 11 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,0,false,0), (13,12,false,0), (7,2,false,0), (14,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca389349b30294eab) (edge c4781a4657d72e7b6) c323b110133224134 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cbd81ddcd09bf75e3 : Rule (edge c5b68179a8ce75502) :=
  labelled_rule c5b68179a8ce75502 c5bd8c58ef6b14a52 c333a878e83ea8d96 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3]).get
    4 3 (by exact @c48fe9f87c80460c8) (by exact @c23283b870e88006f) (by decide) (by decide)

def c1719dc077f581663 : Rule (edge c5b68179a8ce75502) :=
  labelled_rule c5b68179a8ce75502 cf6e31052a120d75e c51a0a3267058d98f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4)]).get
    2 7 (by exact @c7a9b827b73cf5980) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

def cd9584b3b82f1f0bd : Rule (edge c86336c2743ed9143) :=
  labelled_rule c86336c2743ed9143 c66e404d1500c3a2c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @cc26c62a30a8a2811) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3caa0de9fce7962a : Rule (edge c86336c2743ed9143) :=
  labelled_rule c86336c2743ed9143 c4038fb9b25c265fd c4a57b5628e21a0b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c04701d286e06a7d2) (by decide) (by decide)

def c24f4bdf19aa23b31 : Rule (edge cdcf55e477d10267b) :=
  labelled_rule cdcf55e477d10267b c1379f94ec06b1dd4 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @cbfaec163ec752f6f) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3aa336d8702f7f82 : Rule (edge cdcf55e477d10267b) :=
  labelled_rule cdcf55e477d10267b cf6e31052a120d75e cd2f2a93e55e66069 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5)]).get
    2 7 (by exact @c7a9b827b73cf5980) (by exact @c3b0b80730c23dedc) (by decide) (by decide)

theorem cac68bf43969980d1 : PortOrder.Middle (edge c50f14999308e8f3d) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c50f14999308e8f3d) c10c7678017baaeda 20 7 10 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,2,false,0), (7,2,false,0), (12,0,false,0), (13,8,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c50f14999308e8f3d) (edge c4781a4657d72e7b6) c10c7678017baaeda {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce9f0fe66bd5e9bf7 : Universal (edge c9444479062723e1a) 15 :=
  combine_pieces c9444479062723e1a c7af2a3024c59d00c c51c5f0323bff812b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    9 9 (by exact @c24dec78292ceb431) (by exact @c5ea4c8295b32e3a0) (by decide) (by decide)

theorem c807c58fefbd18141 : Universal (edge c0c0e4432d6ec9e0f) 11 :=
  combine_pieces c0c0e4432d6ec9e0f cb23d8d914d854495 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @c68ac1a825e2fa465) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cb6c9753ccb1b15e7 : Rule (edge c82cacb787819a799) :=
  labelled_rule c82cacb787819a799 c4038fb9b25c265fd c0451b5389992dc35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3)]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @cf476af3198773890) (by decide) (by decide)

def c8f9c1ec2e2bd2d1c : Rule (edge c82cacb787819a799) :=
  labelled_rule c82cacb787819a799 c7fc55cdbd335918e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @c6e3fccb4979b6d37) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c26e62ef9b2e98386 : PortOrder.Middle (edge c686d776aa7ce9651) 19 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c686d776aa7ce9651) c3f45e7ecc6fe1a00 19 8 10 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0), (12,7,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c686d776aa7ce9651) (edge c4781a4657d72e7b6) c3f45e7ecc6fe1a00 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccda6fa3a7854fb3b : Universal (edge c61865d147e01438e) 13 :=
  combine_pieces c61865d147e01438e c5621412ea5c38f06 c51a0a3267058d98f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @ce736c2b30c4ebdd2) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem ceccc1de58599adef : Universal (edge ce968c9a0004dfb75) 14 :=
  combine_pieces ce968c9a0004dfb75 c51c5f0323bff812b cff40d2ed260918f0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 7 (by exact @c5ea4c8295b32e3a0) (by exact @cab3845b0147c9242) (by decide) (by decide)

theorem cdf1dc419fcd95970 : Universal (edge c7d28f9cc003a9754) 11 :=
  combine_pieces c7d28f9cc003a9754 c4e570e8c52a4138b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @cd1f5035c87aaadd2) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c726cca577cbf0be1 : PortOrder.Middle (edge c4cca2f11702f7fb8) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4cca2f11702f7fb8) cc0a271e35c3c2707 17 6 8 {6}
    [(0,6,true,0), (7,6,false,0), (8,6,false,0), (1,0,false,0), (2,1,true,0), (4,2,true,0), (5,2,true,0), (10,0,true,0), (9,6,false,0), (3,2,false,0), (11,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4cca2f11702f7fb8) (edge c4781a4657d72e7b6) cc0a271e35c3c2707 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf47b42a52575936c : Rule (edge c423a3229a65ed782) :=
  labelled_rule c423a3229a65ed782 cee678d5aebbaeeb2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c20b439cc7e307dfa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c76363acd5f5a3a75 : Rule (edge c423a3229a65ed782) :=
  labelled_rule c423a3229a65ed782 c4781a4657d72e7b6 c423c502da96e9417 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @ccb37082f05b89ac6) (by decide) (by decide)

theorem c131e5cc3b2167742 : Universal (edge ca6b2d83ff4ba55d9) 9 :=
  combine_pieces ca6b2d83ff4ba55d9 c46af4f45c8099bfd c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @cfcf0c1f472806b93) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c11beb2bd649e9145 : Rule (edge c9a72eb0151e2b7e9) :=
  labelled_rule c9a72eb0151e2b7e9 c189f609d6119be9f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cd52394899e079b9d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbadab3d98fcbb000 : Rule (edge c9a72eb0151e2b7e9) :=
  labelled_rule c9a72eb0151e2b7e9 c1ed2a58968c87da2 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6]).get
    7 3 (by exact @c790f116861bcda95) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c1218eb4501908b58 : Universal (edge c03d68b79e60f73df) 16 :=
  combine_pieces c03d68b79e60f73df cddd3315624e546a5 cb369f3a5b060e1a2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 9 (by exact @c30c98f5ba187b9f9) (by exact @c4728d7666d542efb) (by decide) (by decide)

theorem c4b14d41267bf11ec : PortOrder.Middle (edge c0720d653dc910351) 27 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0720d653dc910351) c3843cf4e6595e03b 27 12 16 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (11,0,true,0), (7,0,false,0), (12,11,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (16,7,false,0), (13,11,true,0), (14,11,true,0), (5,2,true,0), (6,2,true,0), (15,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0720d653dc910351) (edge c4781a4657d72e7b6) c3843cf4e6595e03b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c09f9ca60b1373ada : PortOrder.Middle (edge c44d93d9471cfe48c) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c44d93d9471cfe48c) c8dbb585c1cc685be 24 11 13 {2}
    [(1,2,false,0), (3,2,false,0), (0,1,true,0), (10,0,true,0), (6,0,false,0), (11,10,true,0), (12,10,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (15,6,false,0), (13,10,true,0), (4,2,true,0), (5,2,true,0), (14,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c44d93d9471cfe48c) (edge c4781a4657d72e7b6) c8dbb585c1cc685be {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c527f4051491d37b2 : Rule (edge c63b63f5114f0fa76) :=
  labelled_rule c63b63f5114f0fa76 c39922b1b82fd3bdd c4bafa5ebe562f5d8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c3f7b98ad6255b5b8) (by decide) (by decide)

theorem c74b831032797813a : Universal (edge ce09df2d25f923eea) 11 :=
  combine_pieces ce09df2d25f923eea cb369f3a5b060e1a2 cce18eddf81fad333 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @c4728d7666d542efb) (by exact @cf97326b1a1177b5e) (by decide) (by decide)

theorem s3cap (r t : ℕ) : s3cost r t≤1 := by
  have core : s3coreCost t≤0 := by unfold s3coreCost; omega
  by_cases enough : 4≤r+2*t+1
  · have fallback : max (s3coreCost t) (4-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s3cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem c60b695e6a2a53ae8 : Universal (edge c3165e793cc359389) 8 :=
  combine_pieces c3165e793cc359389 ce9d727a18d356f07 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @cbee8c4e48e8a5ed5) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5f490811c59181a9 : Universal (edge c26c2f5e644e1f587) 13 :=
  combine_pieces c26c2f5e644e1f587 cddd3315624e546a5 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @c30c98f5ba187b9f9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem ce68911e1060ea9bc : Universal (edge ca65fae623a737205) 9 :=
  combine_pieces ca65fae623a737205 c6b93e901acbd27d1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @c116491fdb235ff42) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c34ca01c9937b6d90 : Rule (edge c4b82669a23e3959d) :=
  labelled_rule c4b82669a23e3959d c4038fb9b25c265fd ce9d727a18d356f07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cbee8c4e48e8a5ed5) (by decide) (by decide)

def cb4cde5496bd60883 : Rule (edge c4b82669a23e3959d) :=
  labelled_rule c4b82669a23e3959d c84e6e3a448a9c13c c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @c047311e354f3ecf3) (by exact @c23283b870e88006f) (by decide) (by decide)

def c1e5c17b8e6944e86 : Rule (edge c4b82669a23e3959d) :=
  labelled_rule c4b82669a23e3959d c7f26bb9220e70106 ccfe9346a89f10f18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ccc703347109a2ab0) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

def c073c15f9e63667ea : Rule (edge c4f0a0029d13d2941) :=
  labelled_rule c4f0a0029d13d2941 c7f26bb9220e70106 cdbaec95cdebcc51f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @ccc703347109a2ab0) (by exact @c702e2705e5e0a639) (by decide) (by decide)

def c0893161969058d2f : Rule (edge c2de8799870cf0c0a) :=
  labelled_rule c2de8799870cf0c0a c1fde76dc069582d6 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c87bcfee4b173c715) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c288f46b1e0a947e5 : Rule (edge c2de8799870cf0c0a) :=
  labelled_rule c2de8799870cf0c0a c36ef7c515de87f9a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    7 3 (by exact @ca3d9f946a804c088) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s4cap (r t : ℕ) : s4cost r t≤0 := by
  have core : s4coreCost t≤0 := by unfold s4coreCost; omega
  by_cases enough : 2≤r+2*t+0
  · have fallback : max (s4coreCost t) (2-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s4cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem cbff1a6e520547736 : PortOrder.Middle (edge cbb3ddea897f25b1d) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbb3ddea897f25b1d) cdbcea6381b09b74b 18 8 11 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbb3ddea897f25b1d) (edge c4781a4657d72e7b6) cdbcea6381b09b74b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c33f6a052777f8ce8 : Universal (edge c504016e2976c850d) 13 :=
  combine_pieces c504016e2976c850d cddd3315624e546a5 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @c30c98f5ba187b9f9) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c1a2450028d9c7df1 : Rule (edge c5b6959940f20ea2a) :=
  labelled_rule c5b6959940f20ea2a c4038fb9b25c265fd ca9a0385b9358d8f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c64f95068becb5602) (by decide) (by decide)

theorem cbf3882e18ecb6896 : Universal (edge c241b2d77a6336f31) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c241b2d77a6336f31) 24 _ R ht size
  intro U _ R ht size
  exact cb9ccfdb35aedf4af.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c40a14be925c0cb2e : Universal (edge ccf2965b63d7142c0) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge ccf2965b63d7142c0) 26 _ R ht size
  intro U _ R ht size
  exact c3c8e766692488dea.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cde089ea2991e0970 : PortOrder.Middle (edge ce97721299d538240) 24 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce97721299d538240) c715f41b0be772eed 24 11 15 {2}
    [(1,2,false,0), (4,2,true,0), (5,2,true,0), (3,2,false,0), (0,1,true,0), (12,0,true,0), (8,0,false,0), (13,12,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (14,12,true,0), (6,2,true,0), (7,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce97721299d538240) (edge c4781a4657d72e7b6) c715f41b0be772eed {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7c7e91f710d42847 : PortOrder.Middle (edge ccc7a4bb3abc2ea25) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccc7a4bb3abc2ea25) c7015ecfb3935383c 22 10 13 {2}
    [(1,2,false,0), (4,2,true,0), (3,2,false,0), (0,1,true,0), (11,0,true,0), (7,0,false,0), (12,11,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,11,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccc7a4bb3abc2ea25) (edge c4781a4657d72e7b6) c7015ecfb3935383c {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def caaaa56489029066c : Rule (edge cf52e5ef3b1ee2c17) :=
  labelled_rule cf52e5ef3b1ee2c17 c333a878e83ea8d96 c63ef0cd8e0bff997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @ceefeb630d5cca25e) (by decide) (by decide)

def c2db23ff66324b140 : Rule (edge c19ab7cca51f5f967) :=
  labelled_rule c19ab7cca51f5f967 c318e866e782d32cc c63ef0cd8e0bff997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @cdc2b1b079392c4a9) (by exact @ceefeb630d5cca25e) (by decide) (by decide)

def c0952b9843c905094 : Rule (edge ca8c551f3062e9dd4) :=
  labelled_rule ca8c551f3062e9dd4 c4781a4657d72e7b6 c63ef0cd8e0bff997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @cd06fbaed28e3fe49) (by exact @ceefeb630d5cca25e) (by decide) (by decide)

def c8cfc9c66ca19c300 : Rule (edge ca8c551f3062e9dd4) :=
  labelled_rule ca8c551f3062e9dd4 ca62d18ca48b3dfa8 cce18eddf81fad333 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @c0438b30a0b68fe7b) (by exact @cf97326b1a1177b5e) (by decide) (by decide)

def c3594fc8140b1aa6b : Rule (edge ca8c551f3062e9dd4) :=
  labelled_rule ca8c551f3062e9dd4 c506505ea77394bb5 cf8c91edd16cdbc1d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c4ca3967b0380e087) (by decide) (by decide)

def cdd97b579dc26d876 : Rule (edge cf52e5ef3b1ee2c17) :=
  labelled_rule cf52e5ef3b1ee2c17 c318e866e782d32cc ca50e0380f1a636aa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @ce561aaf504b5cf8e) (by decide) (by decide)

theorem c0c5643f198038692 : PortOrder.Middle (edge c17cb8a6cc6a98376) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c17cb8a6cc6a98376) c90381df95bef2af1 20 9 11 {2}
    [(1,2,false,0), (3,2,false,0), (0,1,true,0), (10,0,true,0), (6,0,false,0), (11,10,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (12,10,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c17cb8a6cc6a98376) (edge c4781a4657d72e7b6) c90381df95bef2af1 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c14098edaaef63556 : Rule (edge cebd126fbae479617) :=
  labelled_rule cebd126fbae479617 ca62d18ca48b3dfa8 ca4500f1637931857 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @c0438b30a0b68fe7b) (by exact @cc6c97be72834fc16) (by decide) (by decide)

def ca47eae07a4be9700 : Rule (edge cd2c769f70304d31f) :=
  labelled_rule cd2c769f70304d31f ca62d18ca48b3dfa8 cfcd34bf086bdd5d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @c0438b30a0b68fe7b) (by exact @c0ed563e7e066eb3d) (by decide) (by decide)

def cceeea4e299992f30 : Rule (edge c46321daa037d31b8) :=
  labelled_rule c46321daa037d31b8 ca62d18ca48b3dfa8 cbc7cb2508d9826a5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @c0438b30a0b68fe7b) (by exact @c8f4805021ac56b61) (by decide) (by decide)

theorem cd1f4c3b1ff046445 : PortOrder.Middle (edge cbe8ee2b5d3fed579) 17 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbe8ee2b5d3fed579) c3b9f811026f01dd6 17 7 9 {2}
    [(1,2,false,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,2,true,0), (6,2,true,0), (3,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbe8ee2b5d3fed579) (edge c4781a4657d72e7b6) c3b9f811026f01dd6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd7b47183a05dad18 : Universal (edge c99d576553ca542c1) 10 :=
  combine_pieces c99d576553ca542c1 ca50e0380f1a636aa c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @ce561aaf504b5cf8e) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3f4e89a9ac291431 : Rule (edge cf5ef1201280c0277) :=
  labelled_rule cf5ef1201280c0277 c333a878e83ea8d96 ca9a0385b9358d8f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c64f95068becb5602) (by decide) (by decide)

theorem cb9fb399d13e2e484 : Universal (edge ce8133712dcb54768) 10 :=
  combine_pieces ce8133712dcb54768 c84e6e3a448a9c13c c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @c047311e354f3ecf3) (by exact @c23283b870e88006f) (by decide) (by decide)

def ca7bcdc1f3dc1cddf : Rule (edge c79c468a6557d2cd2) :=
  labelled_rule c79c468a6557d2cd2 c7f26bb9220e70106 c619b849d39f7c866 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ccc703347109a2ab0) (by exact @c1c5bf45b16136865) (by decide) (by decide)

def cbdbbbeee33c84c48 : Rule (edge c81bc31c65a8e673a) :=
  labelled_rule c81bc31c65a8e673a c7f26bb9220e70106 c6c7f05bb7522a97d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @ccc703347109a2ab0) (by exact @cf3bab5e57a4620f2) (by decide) (by decide)

def ca791fd8101d1d829 : Rule (edge cfa47746d72b8ad08) :=
  labelled_rule cfa47746d72b8ad08 c4038fb9b25c265fd c08f910c6c5d14686 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c8284aa92710aa318) (by decide) (by decide)

theorem cfbb5a7775470d079 : PortOrder.Middle (edge c5064304ac13eecb4) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5064304ac13eecb4) c74570e20207e03b5 14 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (4,2,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5064304ac13eecb4) (edge c4781a4657d72e7b6) c74570e20207e03b5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce1f1d094cd187094 : Rule (edge c5064304ac13eecb4) :=
  labelled_rule c5064304ac13eecb4 c2bb3226db03bf6de c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7]).get
    8 0 (by exact @c5befdd6546b6af78) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c348f123fbbdae9cf : Rule (edge c5064304ac13eecb4) :=
  labelled_rule c5064304ac13eecb4 c506505ea77394bb5 c6c7f05bb7522a97d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @cf3bab5e57a4620f2) (by decide) (by decide)

def ce71088a598e06de4 : Rule (edge c5064304ac13eecb4) :=
  labelled_rule c5064304ac13eecb4 c318e866e782d32cc ceb6d35e1c6da1e47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @ce358ee37b2f99da7) (by decide) (by decide)

theorem c43f00005afb2b3fc : Universal (edge c8879d1429aeecc3c) 12 :=
  combine_pieces c8879d1429aeecc3c c2454bc19a746721f c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @c783b0f18c309ad36) (by exact @c23283b870e88006f) (by decide) (by decide)

def c5f298e7e5c378188 : Rule (edge c6cefcca97abb9c27) :=
  labelled_rule c6cefcca97abb9c27 c7517c4eb6b9365ab c619b849d39f7c866 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @c33502228f278a7e3) (by exact @c1c5bf45b16136865) (by decide) (by decide)

theorem s5cap (r t : ℕ) : s5cost r t≤0 := by
  have core : s5coreCost t≤0 := by unfold s5coreCost; omega
  by_cases enough : 3≤r+2*t+0
  · have fallback : max (s5coreCost t) (3-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s5cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def c58abedcf757b131d : Rule (edge c2e18986bb6a172cc) :=
  labelled_rule c2e18986bb6a172cc cb68b9144b7df1f59 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @c96cbd331ea4ef735) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c932db9c0695c1690 : Rule (edge ca1e37c24fc6af8bb) :=
  labelled_rule ca1e37c24fc6af8bb cb45842e451344a30 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4]).get
    6 5 (by exact @ce33bc70a95f8b043) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c308a86cd45ecedfb : Rule (edge ca1e37c24fc6af8bb) :=
  labelled_rule ca1e37c24fc6af8bb c9fb9ebe03fe37527 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    12 2 (by exact @c71dd04f704182b33) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c0f40b40d6809fd43 : Rule (edge ca1e37c24fc6af8bb) :=
  labelled_rule ca1e37c24fc6af8bb c34c77c07615c167f c6908af8c87dfe9b6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    11 4 (by exact @c447d511931adee0e) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c844cf13ca342d0fe : Rule (edge c2e18986bb6a172cc) :=
  labelled_rule c2e18986bb6a172cc c9fb9ebe03fe37527 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    12 3 (by exact @c71dd04f704182b33) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c874c0a899e572b25 : Universal (edge c4c4a4d110704fb74) 24 := by
  intro V _ R ht size
  exact c5f99b4361cc5ef3f.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb9c291210091a131 : Universal (edge ce0eec3844226d931) 26 := by
  intro V _ R ht size
  exact c40a2cf64b1ee3e84.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cd8742887d1c3372a : Universal (edge c35c9e9fb720e36a1) 28 := by
  intro V _ R ht size
  exact c789d8e5ed2e60123.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cc9d29e5ad4f189df : Universal (edge c0a2ff3f05c6b409b) 30 := by
  intro V _ R ht size
  exact cdc4bc573883296a0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c110d0fac7a9c1682 : Universal (edge cfb12be8e72979c11) 32 := by
  intro V _ R ht size
  exact c55d6e59ba98bcae5.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cbe16c7ce531463da : Universal (edge cec2aea0380affb3a) 34 := by
  intro V _ R ht size
  exact cf0055b1aa64179a1.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c227a8f5ab9732029 : Universal (edge cf4b68697c50a2a10) 36 := by
  intro V _ R ht size
  exact c0e84a48e8cbb8637.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c81b3a7955cdf5424 : Universal (edge c05676e477ead01d5) 13 :=
  combine_pieces c05676e477ead01d5 c34c48e5c53b21761 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @c4ce36e91b7f556f8) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c50d0f1e7b84d80e3 : Rule (edge c69f3bb2432dd9561) :=
  labelled_rule c69f3bb2432dd9561 c60dfb03afe6070d1 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3]).get
    4 3 (by exact @cbe30d954cb02669a) (by exact @c23283b870e88006f) (by decide) (by decide)

def cd3737df4f0fa082c : Rule (edge c69f3bb2432dd9561) :=
  labelled_rule c69f3bb2432dd9561 cf6e31052a120d75e ccfe9346a89f10f18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 6 (by exact @c7a9b827b73cf5980) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

def c100cb8a70b8c4015 : Rule (edge c2d6c4da6ac8dcdec) :=
  labelled_rule c2d6c4da6ac8dcdec c23c160a343dda29e ce9d727a18d356f07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @cbee8c4e48e8a5ed5) (by decide) (by decide)

theorem c01191323c02956b9 : Universal (edge c78a53794de2c585e) 9 :=
  LeafCertificates.relabel c78a53794de2c585e c6b93e901acbd27d1 ([1, 2, 3, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @c116491fdb235ff42) (by decide)

def cb2ca2d484975d7b2 : Rule (edge ced01f9c9b5c59624) :=
  labelled_rule ced01f9c9b5c59624 ca62d18ca48b3dfa8 ccfe9346a89f10f18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 6 (by exact @c0438b30a0b68fe7b) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

def c7cb610ecb046e73a : Rule (edge ced01f9c9b5c59624) :=
  labelled_rule ced01f9c9b5c59624 c318e866e782d32cc ce9d727a18d356f07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @cbee8c4e48e8a5ed5) (by decide) (by decide)

theorem cef3c927d8bf19fb5 : Universal (edge c3823a93cb9d324ce) 15 :=
  combine_pieces c3823a93cb9d324ce c34c48e5c53b21761 ce9a9fe1773e586bb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 8 (by exact @c4ce36e91b7f556f8) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def c2e2df6bf87ead9e7 : Rule (edge c3dc710a3820bbfdb) :=
  labelled_rule c3dc710a3820bbfdb c39922b1b82fd3bdd ce1e0222b86322142 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c3e68127731f5993d) (by decide) (by decide)

def c84883c186acfaa5c : Rule (edge c67dc02148c4f7f35) :=
  labelled_rule c67dc02148c4f7f35 c39922b1b82fd3bdd cf3828014f4936468 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c523b4ba74c84dc2d) (by decide) (by decide)

def c82056f0657e40514 : Rule (edge c2c9e3bc804538b83) :=
  labelled_rule c2c9e3bc804538b83 c39922b1b82fd3bdd ce8b8f243e7738b8b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c12c7081d01176b5b) (by decide) (by decide)

def cf4541cb71490e3be : Rule (edge ccb0101e77b39b984) :=
  labelled_rule ccb0101e77b39b984 cf1f99497ee7ca63e c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @ca9dd0f6903a9b005) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cc0121636a32907a4 : Rule (edge ccb0101e77b39b984) :=
  labelled_rule ccb0101e77b39b984 ce6be4d07246a9e22 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c8fa395291158c4a5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6620957cbaa553bf : Rule (edge c4825fe9cec0b7bd5) :=
  labelled_rule c4825fe9cec0b7bd5 c39922b1b82fd3bdd c139c905d6b4e4a53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7)]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c08c16c48291e1209) (by decide) (by decide)

def c33853b9500b3ff43 : Rule (edge c5a892628da37567a) :=
  labelled_rule c5a892628da37567a cd08adc3731cba15e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @c60586e8e0acb467a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8552acdee259a53a : Rule (edge c5a892628da37567a) :=
  labelled_rule c5a892628da37567a c333a878e83ea8d96 ce09b700fa10a4305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @c23283b870e88006f) (by exact @c573916a96abaf2f6) (by decide) (by decide)

def ca19e8e92bde72711 : Rule (edge c5a892628da37567a) :=
  labelled_rule c5a892628da37567a c39922b1b82fd3bdd ce184b2d5dc92059c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 3 (by exact @c066a270a282d42d0) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def ca30835f0798f46fb : Rule (edge c055385ce57fec9bc) :=
  labelled_rule c055385ce57fec9bc c506505ea77394bb5 c139c905d6b4e4a53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c08c16c48291e1209) (by decide) (by decide)

def c248febd71feb43f8 : Rule (edge c055385ce57fec9bc) :=
  labelled_rule c055385ce57fec9bc ce09b700fa10a4305 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @c573916a96abaf2f6) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c66caf298831a399d : Rule (edge cae7bc9e2425e91d0) :=
  labelled_rule cae7bc9e2425e91d0 c23c160a343dda29e ce39ffe278cdf5c90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c1f0ec62fca637b92) (by decide) (by decide)

theorem c726c928de47bc4b4 : PortOrder.Middle (edge caf24061aaf4b631a) 33 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge caf24061aaf4b631a) ce1818aa41ecf3b9a 33 14 16 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (0,1,false,0), (8,0,true,0), (12,0,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caf24061aaf4b631a) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3e1a5bbf2fcabd85 : Universal (edge cb3a865c450b88261) 17 :=
  combine_pieces cb3a865c450b88261 c34c48e5c53b21761 c21d6b4b6e2e72874 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 10 (by exact @c4ce36e91b7f556f8) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

theorem c1bb268ff14b7f355 : Universal (edge ca64c0c701096c4ad) 15 :=
  combine_pieces ca64c0c701096c4ad c21d6b4b6e2e72874 c27f045482b4c24b2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @c96a43e456a0e89a4) (by exact @c76806c73759d4979) (by decide) (by decide)

def c11cfd6bc5bfaa1b3 : Rule (edge c6f15ec0aeb47dee0) :=
  labelled_rule c6f15ec0aeb47dee0 c39922b1b82fd3bdd cb777434cc9aaa5e8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c62d55f7d0b79f896) (by decide) (by decide)

def c4a21dc820afdc935 : Rule (edge caa810bd72bf2f8d9) :=
  labelled_rule caa810bd72bf2f8d9 c39922b1b82fd3bdd ca876a0e2ab533926 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @cd80a0f7b884c2258) (by decide) (by decide)

def c9996d577b2c83410 : Rule (edge c4aea97b39a260247) :=
  labelled_rule c4aea97b39a260247 cf1f99497ee7ca63e c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @ca9dd0f6903a9b005) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cc57ef3e2553a5d4d : Rule (edge c4aea97b39a260247) :=
  labelled_rule c4aea97b39a260247 c506505ea77394bb5 ca876a0e2ab533926 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cd80a0f7b884c2258) (by decide) (by decide)

def c04216bfe32a781b8 : Rule (edge ced9cd27067ee846a) :=
  labelled_rule ced9cd27067ee846a c39922b1b82fd3bdd c215b9eeb86b4f405 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @cf3e5c86766ea86aa) (by decide) (by decide)

def c9384a2b86d9b762c : Rule (edge c0147f3f776f068bf) :=
  labelled_rule c0147f3f776f068bf ce09b700fa10a4305 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @c573916a96abaf2f6) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c1802849d94e1dad1 : Rule (edge c0147f3f776f068bf) :=
  labelled_rule c0147f3f776f068bf c506505ea77394bb5 c215b9eeb86b4f405 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cf3e5c86766ea86aa) (by decide) (by decide)

def cb789a103b13bd079 : Rule (edge c7b69021431a5bb19) :=
  labelled_rule c7b69021431a5bb19 c23c160a343dda29e ca3f1085d8f1fb053 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @cc9c127fc02313018) (by decide) (by decide)

theorem c85abf5b3c733789e : Universal (edge cb4104d83a7bf9508) 14 :=
  combine_pieces cb4104d83a7bf9508 c34c48e5c53b21761 c51a0a3267058d98f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 7 (by exact @c4ce36e91b7f556f8) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem c05fa1bb9b870f186 : PortOrder.Middle (edge c4eeacf4c40375f8a) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4eeacf4c40375f8a) c3f5e0a1f540634dd 24 10 12 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (12,11,false,0), (13,11,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (10,7,true,0), (14,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4eeacf4c40375f8a) (edge c4781a4657d72e7b6) c3f5e0a1f540634dd {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdfb83088f8300df2 : Universal (edge c1544664b3ca3a48a) 13 :=
  combine_pieces c1544664b3ca3a48a c27f045482b4c24b2 c51a0a3267058d98f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 7 (by exact @c76806c73759d4979) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

def c8eebf12a8513378c : Rule (edge ca4a2bdaf966b5c6f) :=
  labelled_rule ca4a2bdaf966b5c6f c4038fb9b25c265fd c4f913935edc9cd1d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 6 (by exact @cc08c759421f57f75) (by exact @c466b49a295a2bc5b) (by decide) (by decide)

def c88590fc8171099ab : Rule (edge c95db5e0185c2200b) :=
  labelled_rule c95db5e0185c2200b c333a878e83ea8d96 c4f913935edc9cd1d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @c466b49a295a2bc5b) (by decide) (by decide)

def c7bad6b27ccec8f95 : Rule (edge c0185da79f2aaf14b) :=
  labelled_rule c0185da79f2aaf14b c318e866e782d32cc cf1f99497ee7ca63e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1]).get
    2 5 (by exact @cdc2b1b079392c4a9) (by exact @ca9dd0f6903a9b005) (by decide) (by decide)

def c07fc7ce3a47dd3d7 : Rule (edge c4aaedb00071d6d67) :=
  labelled_rule c4aaedb00071d6d67 c318e866e782d32cc ce09b700fa10a4305 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @cdc2b1b079392c4a9) (by exact @c573916a96abaf2f6) (by decide) (by decide)

def c724b99b23fdb8dcb : Rule (edge c4aaedb00071d6d67) :=
  labelled_rule c4aaedb00071d6d67 c506505ea77394bb5 c2b05a65f8ff651aa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @c7227043c9b76d235) (by exact @cebb2447e0d985586) (by decide) (by decide)

def ccc78bfb98d574442 : Rule (edge c95db5e0185c2200b) :=
  labelled_rule c95db5e0185c2200b c318e866e782d32cc cc531506281b4af44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

theorem c2a7201ed03bed864 : Universal (edge ccb075213b30108c0) 10 :=
  LeafCertificates.relabel ccb075213b30108c0 ce39ffe278cdf5c90 ([1, 0, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @c1f0ec62fca637b92) (by decide)

theorem c885af73a12dfeaa3 : PortOrder.Middle (edge c7d12a2d41ecffa9f) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7d12a2d41ecffa9f) cc1881b73bae0dc75 22 10 11 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (11,10,false,0), (12,10,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (9,6,true,0), (13,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7d12a2d41ecffa9f) (edge c4781a4657d72e7b6) cc1881b73bae0dc75 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

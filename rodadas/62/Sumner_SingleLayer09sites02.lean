import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x11
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x08
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x07
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def ceb6733f59ff8d930 : Rule (edge c809039c9b383bff1) :=
  labelled_rule c809039c9b383bff1 c506505ea77394bb5 c1bb1145945f7a8e8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c43a9dc3c2f0038bf) (by decide) (by decide)

theorem cc70b23399ea1bd4b : Universal (edge c809039c9b383bff1) 25 :=
  ScoreSeed.by_scores ([c53e11d3693aef449, c2f8c66393c64a9fa, ceb6733f59ff8d930, cd3a2edf5ca4f5072] : List (Rule (edge c809039c9b383bff1))).get 25 10 13 (by decide) (PortOrder.turn_middle (D:=edge c809039c9b383bff1) (E:=edge c5fb3fe945c0a8f36) (by decide) ceae5da0d5ce7ce4b (by decide))

theorem c8860df701b7b12fd : Universal (edge c218af34f9f06c53c) 25 :=
  combine_pieces c218af34f9f06c53c c809039c9b383bff1 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13]).get
    25 2 (by exact @cc70b23399ea1bd4b) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c5f9f2b76e5862c3f : Rule (edge c1355ea1408863d94) :=
  labelled_rule c1355ea1408863d94 c506505ea77394bb5 c218af34f9f06c53c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c8860df701b7b12fd) (by decide) (by decide)

theorem cba6ef49846f76428 : Universal (edge c1355ea1408863d94) 31 :=
  ScoreSeed.by_scores ([c680aef2ff5228916, cd98e6ca0e38bfdee, c5f9f2b76e5862c3f] : List (Rule (edge c1355ea1408863d94))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c1355ea1408863d94) (E:=edge ce31b96a9c186d26b) (by decide) cd65f9f2ecd2d69de (by decide))

theorem s12r1t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 1 0) 31 :=
  SingleCatalog.placed _ c1355ea1408863d94 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cba6ef49846f76428) (by decide)

def cf128ed86990c53d6 : Rule (edge c78b721f47b808145) :=
  labelled_rule c78b721f47b808145 c333a878e83ea8d96 cb98c164bdf59d50c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 21 (by exact @c23283b870e88006f) (by exact @c8c885729ea285d10) (by decide) (by decide)

def c6e9ea2b5e99b08e8 : Rule (edge c361008496fce562c) :=
  labelled_rule c361008496fce562c c318e866e782d32cc cdb988f8beddd5e25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c11a0fc987dbad11d) (by decide) (by decide)

theorem cbcfc7a093c74c953 : Universal (edge cd245ad400ab06fbf) 20 :=
  by_window ([c29eeb60a1b5c2295, cdc0e9fe51cb7b2f8, c61635dfe3a18c239] : List (Rule (edge cd245ad400ab06fbf))).get 20 0 10 (by decide) (by decide)

def c6065b7c11112de87 : Rule (edge c361008496fce562c) :=
  labelled_rule c361008496fce562c c506505ea77394bb5 cd245ad400ab06fbf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cbcfc7a093c74c953) (by decide) (by decide)

theorem c0567c7c4c318a5ac : Universal (edge c361008496fce562c) 22 :=
  by_window ([c0e0374536f9175d9, c6e9ea2b5e99b08e8, c6065b7c11112de87, c43e7ffd7ab09f71e] : List (Rule (edge c361008496fce562c))).get 22 0 11 (by decide) (by decide)

def c81d4fc85a3cb8690 : Rule (edge c9b69001e65db2319) :=
  labelled_rule c9b69001e65db2319 c506505ea77394bb5 c361008496fce562c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c0567c7c4c318a5ac) (by decide) (by decide)

def c696f6eea64801f49 : Rule (edge c9b69001e65db2319) :=
  labelled_rule c9b69001e65db2319 c333a878e83ea8d96 cdb988f8beddd5e25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c11a0fc987dbad11d) (by decide) (by decide)

theorem cafc97e69341523ec : Universal (edge c9b69001e65db2319) 26 :=
  ScoreSeed.by_scores ([cb5c56506cb33e774, c4620977585ab6da3, c81d4fc85a3cb8690, c696f6eea64801f49] : List (Rule (edge c9b69001e65db2319))).get 26 10 13 (by decide) (PortOrder.turn_middle (D:=edge c9b69001e65db2319) (E:=edge cbc097882b4dc9ee0) (by decide) c7707bfb5df42ae90 (by decide))

theorem c12fd5fec43c30efe : Universal (edge c7ca4a27348a79f23) 26 :=
  combine_pieces c7ca4a27348a79f23 c9b69001e65db2319 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14]).get
    26 2 (by exact @cafc97e69341523ec) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def ca3e96e08503ab489 : Rule (edge c78b721f47b808145) :=
  labelled_rule c78b721f47b808145 c506505ea77394bb5 c7ca4a27348a79f23 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c12fd5fec43c30efe) (by decide) (by decide)

theorem c9d59b35f73248769 : Universal (edge c78b721f47b808145) 33 :=
  ScoreSeed.by_scores ([ceee4d48a4e579488, cf128ed86990c53d6, ca3e96e08503ab489, c8833a4ff0889c135] : List (Rule (edge c78b721f47b808145))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c78b721f47b808145) (E:=edge c4781f37193377a90) (by decide) c3550ed450874536d (by decide))

theorem s12r2t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 2 0) 33 :=
  SingleCatalog.placed _ c78b721f47b808145 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c9d59b35f73248769) (by decide)

theorem c3875a9e2f1851c4a : Universal (edge c2d81428b6188ff79) 22 :=
  LeafCertificates.relabel c2d81428b6188ff79 c361008496fce562c ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 4, 12, 13]).get false (by decide) (by decide) (by exact @c0567c7c4c318a5ac) (by decide)

def c08fa745e0799bec1 : Rule (edge c038e5862fd5ab00c) :=
  labelled_rule c038e5862fd5ab00c c506505ea77394bb5 c2d81428b6188ff79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c3875a9e2f1851c4a) (by decide) (by decide)

theorem c4c68d69da91967fb : Universal (edge c038e5862fd5ab00c) 24 :=
  by_window ([cd2f9e5fe6739c95b, cba23e1d8fb2a1308, c08fa745e0799bec1, c5fd8ec92908b3b2f] : List (Rule (edge c038e5862fd5ab00c))).get 24 0 11 (by decide) (by decide)

def cefc3a11986343657 : Rule (edge cdb19de6beed30712) :=
  labelled_rule cdb19de6beed30712 c506505ea77394bb5 c038e5862fd5ab00c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c4c68d69da91967fb) (by decide) (by decide)

theorem cb7566a9fe6cbb179 : Universal (edge cdb19de6beed30712) 28 :=
  by_window ([ccbdfb64805257d74, cefc3a11986343657, ce4fc53a0ae7a3b88] : List (Rule (edge cdb19de6beed30712))).get 28 0 14 (by decide) (by decide)

theorem caf38115de85f1714 : Universal (edge c1f98aad5eeacb285) 28 :=
  combine_pieces c1f98aad5eeacb285 cdb19de6beed30712 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14, .inl 15]).get
    28 2 (by exact @cb7566a9fe6cbb179) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c879376f0450442c1 : Rule (edge c46135fe1b943745f) :=
  labelled_rule c46135fe1b943745f c506505ea77394bb5 c1f98aad5eeacb285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @caf38115de85f1714) (by decide) (by decide)

theorem cc839414884dad1b0 : Universal (edge c46135fe1b943745f) 35 :=
  ScoreSeed.by_scores ([c152a19abad55205b, cc69147a1151cce5b, c879376f0450442c1, c23d9f229d4c9ae8b] : List (Rule (edge c46135fe1b943745f))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge c46135fe1b943745f) (E:=edge c84bf3899f1627d5f) (by decide) c0748d6685479f09a (by decide))

theorem s12r3t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 3 0) 35 :=
  SingleCatalog.placed _ c46135fe1b943745f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc839414884dad1b0) (by decide)

theorem cacb93fba56369a3b : Universal (edge c7cea9db0cbf49de0) 20 :=
  ScoreSeed.by_scores ([cf061721f7f68bde4, c420cd3b4afa691c6, ca04a530001c09025, c927b75bb1175b2eb] : List (Rule (edge c7cea9db0cbf49de0))).get 20 7 10 (by decide) (PortOrder.turn_middle (D:=edge c7cea9db0cbf49de0) (E:=edge cc7c9415ff3918964) (by decide) c322d2151a908abb9 (by decide))

def c48e51c97511664e7 : Rule (edge c89a72cc6f1cdfcbc) :=
  labelled_rule c89a72cc6f1cdfcbc c506505ea77394bb5 c7cea9db0cbf49de0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cacb93fba56369a3b) (by decide) (by decide)

theorem c0f52733e44f5a8d2 : Universal (edge c89a72cc6f1cdfcbc) 23 :=
  ScoreSeed.by_scores ([cc21fa2d21b89fa56, c6369105962725644, c48e51c97511664e7] : List (Rule (edge c89a72cc6f1cdfcbc))).get 23 8 13 (by decide) (PortOrder.turn_middle (D:=edge c89a72cc6f1cdfcbc) (E:=edge cd8b88f5093ac0514) (by decide) c0ca0d42f2ac1607f (by decide))

theorem caa527abf66df53e6 : Universal (edge c30565b703097f61a) 23 :=
  combine_pieces c30565b703097f61a c89a72cc6f1cdfcbc cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13]).get
    23 2 (by exact @c0f52733e44f5a8d2) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c56a61a5347e06761 : Rule (edge c75301e01575d7c3c) :=
  labelled_rule c75301e01575d7c3c c506505ea77394bb5 c30565b703097f61a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @caa527abf66df53e6) (by decide) (by decide)

def c36523e6a9d3ed5d1 : Rule (edge c75301e01575d7c3c) :=
  labelled_rule c75301e01575d7c3c c333a878e83ea8d96 c7aebc125ff4e032c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @cea0161a032556c6e) (by decide) (by decide)

theorem c9859565ef3fcf815 : Universal (edge c75301e01575d7c3c) 31 :=
  ScoreSeed.by_scores ([cf6501c422ecc3b86, c56a61a5347e06761, c36523e6a9d3ed5d1] : List (Rule (edge c75301e01575d7c3c))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c75301e01575d7c3c) (E:=edge c7ae2720ced3be01f) (by decide) c0e7fcd90ae16d3a1 (by decide))

theorem s12r0t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 0 1) 31 :=
  SingleCatalog.placed _ c75301e01575d7c3c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9859565ef3fcf815) (by decide)

def ca905af73c3c07a7a : Rule (edge ce261153831f5aefb) :=
  labelled_rule ce261153831f5aefb c4038fb9b25c265fd c7aebc125ff4e032c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @cea0161a032556c6e) (by decide) (by decide)

theorem cf0e20c1f90511a76 : Universal (edge c6829397c936537d8) 20 :=
  LeafCertificates.relabel c6829397c936537d8 c7cea9db0cbf49de0 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 4]).get false (by decide) (by decide) (by exact @cacb93fba56369a3b) (by decide)

def cc644165e4faca74c : Rule (edge c34041b5c87bba4f3) :=
  labelled_rule c34041b5c87bba4f3 c506505ea77394bb5 c6829397c936537d8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf0e20c1f90511a76) (by decide) (by decide)

theorem c43b4c364d6b8dd02 : Universal (edge c34041b5c87bba4f3) 22 :=
  by_window ([c82b20c10861a48a0, cc644165e4faca74c, c57e02ff04dd13695] : List (Rule (edge c34041b5c87bba4f3))).get 22 0 11 (by decide) (by decide)

def ce002f23374773a01 : Rule (edge cbcb28e16ea13111a) :=
  labelled_rule cbcb28e16ea13111a c506505ea77394bb5 c34041b5c87bba4f3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c43b4c364d6b8dd02) (by decide) (by decide)

theorem c8a17028997e545ae : Universal (edge cbcb28e16ea13111a) 25 :=
  ScoreSeed.by_scores ([cd7d3c0f0163c8bfc, c587dd584800048ae, ce002f23374773a01, c43b1fd665e3b04fd] : List (Rule (edge cbcb28e16ea13111a))).get 25 9 13 (by decide) (PortOrder.turn_middle (D:=edge cbcb28e16ea13111a) (E:=edge c621548080a74eace) (by decide) c1ba2f857059c3986 (by decide))

theorem c5e1aa5eff4537964 : Universal (edge cab62861f93f2aa3f) 25 :=
  combine_pieces cab62861f93f2aa3f cbcb28e16ea13111a cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14]).get
    25 2 (by exact @c8a17028997e545ae) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c23ed65d316baa4b2 : Rule (edge ce261153831f5aefb) :=
  labelled_rule ce261153831f5aefb c506505ea77394bb5 cab62861f93f2aa3f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c5e1aa5eff4537964) (by decide) (by decide)

theorem ce7d5a72bc8e71ef5 : Universal (edge ce261153831f5aefb) 33 :=
  ScoreSeed.by_scores ([ceb5ed63b13556529, ca905af73c3c07a7a, c23ed65d316baa4b2] : List (Rule (edge ce261153831f5aefb))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge ce261153831f5aefb) (E:=edge c6ed99fcd140ab177) (by decide) cd0451d7481144738 (by decide))

theorem s12r1t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 1 1) 33 :=
  SingleCatalog.placed _ ce261153831f5aefb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce7d5a72bc8e71ef5) (by decide)

def cebe08516f829a02d : Rule (edge cecff3dfac1a3f552) :=
  labelled_rule cecff3dfac1a3f552 c23c160a343dda29e c7aebc125ff4e032c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cea0161a032556c6e) (by decide) (by decide)

def cc08a9f2d754a7803 : Rule (edge c9609221f639ccdb3) :=
  labelled_rule c9609221f639ccdb3 c506505ea77394bb5 c23007f2e61b168c1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c4c8cf76a860d3a2c) (by decide) (by decide)

theorem c079b417c5b9409fa : Universal (edge c9609221f639ccdb3) 23 :=
  by_window ([cea355f126e49d9dc, ccdb6483f510ee6eb, cc08a9f2d754a7803, cc6a3b9a5ce588b61] : List (Rule (edge c9609221f639ccdb3))).get 23 0 11 (by decide) (by decide)

def c52add106eb415eea : Rule (edge c60ecea8afd8ae37e) :=
  labelled_rule c60ecea8afd8ae37e c506505ea77394bb5 c9609221f639ccdb3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c079b417c5b9409fa) (by decide) (by decide)

theorem cb62080ccb3c55b9d : Universal (edge c60ecea8afd8ae37e) 26 :=
  ScoreSeed.by_scores ([cabd3098a7d7e44f7, c2c07d23dcfcb4654, c52add106eb415eea, c1c3e1957dd67e987] : List (Rule (edge c60ecea8afd8ae37e))).get 26 9 13 (by decide) (PortOrder.turn_middle (D:=edge c60ecea8afd8ae37e) (E:=edge c5e8627822458e61f) (by decide) cfd36418f8519df7c (by decide))

theorem c4e95f814189a8079 : Universal (edge c2a2fe17bfa4141e9) 26 :=
  combine_pieces c2a2fe17bfa4141e9 c60ecea8afd8ae37e cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @cb62080ccb3c55b9d) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cc5f0153a8239d169 : Rule (edge cecff3dfac1a3f552) :=
  labelled_rule cecff3dfac1a3f552 c506505ea77394bb5 c2a2fe17bfa4141e9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c4e95f814189a8079) (by decide) (by decide)

theorem c53be8af028c450bf : Universal (edge cecff3dfac1a3f552) 35 :=
  ScoreSeed.by_scores ([ce33cfd251ffa332e, cebe08516f829a02d, cc5f0153a8239d169] : List (Rule (edge cecff3dfac1a3f552))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge cecff3dfac1a3f552) (E:=edge cf8b7e18c20df8754) (by decide) c67f3df6664daf522 (by decide))

theorem s12r2t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 2 1) 35 :=
  SingleCatalog.placed _ cecff3dfac1a3f552 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c53be8af028c450bf) (by decide)

theorem s12r0t2 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 0 2) 33 :=
  SingleCatalog.placed _ cf365597b7fee12d8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c09b18a6e3be2c144) (by decide)

theorem s12proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true r t)
    (29+2*r+2*t+s12cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s12cost r t)
  unfold s12cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s12r0t2 R ht
  exact s12tail r t _ (by omega) (by omega) R ht

noncomputable def s12 : SingleCatalog.Site :=
  ⟨"c16-028560334",c9bf4c81222ac0f5a,2,true,s12cost,1,s12cap,fun r t => by exact @s12proved r t⟩

theorem s13r1t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c1355ea1408863d94 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cba6ef49846f76428) (by decide)

theorem s13r2t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c78b721f47b808145 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c9d59b35f73248769) (by decide)

theorem s13r3t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 3 0) 35 :=
  SingleCatalog.placed _ c46135fe1b943745f (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc839414884dad1b0) (by decide)

theorem s13r0t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c75301e01575d7c3c (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9859565ef3fcf815) (by decide)

theorem s13r1t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 1 1) 33 :=
  SingleCatalog.placed _ ce261153831f5aefb (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce7d5a72bc8e71ef5) (by decide)

theorem s13r2t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cecff3dfac1a3f552 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c53be8af028c450bf) (by decide)

theorem s13r0t2 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 0 2) 33 :=
  SingleCatalog.placed _ cf365597b7fee12d8 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c09b18a6e3be2c144) (by decide)

theorem s13proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true r t)
    (29+2*r+2*t+s13cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s13cost r t)
  unfold s13cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s13r0t2 R ht
  exact s13tail r t _ (by omega) (by omega) R ht

noncomputable def s13 : SingleCatalog.Site :=
  ⟨"c16-028560334",c9bf4c81222ac0f5a,6,true,s13cost,1,s13cap,fun r t => by exact @s13proved r t⟩

theorem s14r1t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 1 0) 31 :=
  SingleCatalog.placed _ c1355ea1408863d94 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cba6ef49846f76428) (by decide)

theorem s14r2t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 2 0) 33 :=
  SingleCatalog.placed _ c78b721f47b808145 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c9d59b35f73248769) (by decide)

theorem s14r3t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 3 0) 35 :=
  SingleCatalog.placed _ c46135fe1b943745f (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc839414884dad1b0) (by decide)

theorem s14r0t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 0 1) 31 :=
  SingleCatalog.placed _ c75301e01575d7c3c (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9859565ef3fcf815) (by decide)

theorem s14r1t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 1 1) 33 :=
  SingleCatalog.placed _ ce261153831f5aefb (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce7d5a72bc8e71ef5) (by decide)

theorem s14r2t1 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 2 1) 35 :=
  SingleCatalog.placed _ cecff3dfac1a3f552 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c53be8af028c450bf) (by decide)

theorem s14r0t2 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 0 2) 33 :=
  SingleCatalog.placed _ cf365597b7fee12d8 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c09b18a6e3be2c144) (by decide)

theorem s14proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true r t)
    (29+2*r+2*t+s14cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s14cost r t)
  unfold s14cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s14r0t2 R ht
  exact s14tail r t _ (by omega) (by omega) R ht

noncomputable def s14 : SingleCatalog.Site :=
  ⟨"c16-028560334",c9bf4c81222ac0f5a,10,true,s14cost,1,s14cap,fun r t => by exact @s14proved r t⟩

theorem s22tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s22coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c3bc113bda2ecbdfb)) (p:=2) (edge cdd996fb7208bfbb2) {1} 3 ⟨s22labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cdd996fb7208bfbb2) {1} (by exact @cc9f06b14ae278a85)
    (by omega) (by decide) (fun h => by exact @s22pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cf6d9744f1dc29e0c : Universal (edge c9ec62632489676f3) 22 :=
  LeafCertificates.relabel c9ec62632489676f3 c1bb1145945f7a8e8 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 5, 6, 7, 12]).get false (by decide) (by decide) (by exact @c43a9dc3c2f0038bf) (by decide)

theorem c49da24be0c650544 : Universal (edge c9558c3dead3f5608) 22 :=
  combine_pieces c9558c3dead3f5608 c9ec62632489676f3 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12]).get
    22 4 (by exact @cf6d9744f1dc29e0c) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c6d5ef1ee5f9689c4 : Rule (edge ca40c8897f75ff71b) :=
  labelled_rule ca40c8897f75ff71b c506505ea77394bb5 c9558c3dead3f5608 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c49da24be0c650544) (by decide) (by decide)

theorem c66312f69dca8cb66 : Universal (edge ca40c8897f75ff71b) 31 :=
  ScoreSeed.by_scores ([ccc46edd66fb334e3, c6d5ef1ee5f9689c4, c118f91741d9b1cd5] : List (Rule (edge ca40c8897f75ff71b))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge ca40c8897f75ff71b) (E:=edge c5bfa62bf1d37258c) (by decide) c9d0bd4bf80ae3181 (by decide))

theorem s22r1t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 1 0) 31 :=
  SingleCatalog.placed _ ca40c8897f75ff71b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c66312f69dca8cb66) (by decide)

theorem c76abbceca725bee4 : Universal (edge c7632848a24ec0feb) 22 :=
  LeafCertificates.relabel c7632848a24ec0feb c361008496fce562c ([0, 1, 2, 3, 4, 8, 9, 10, 11, 5, 6, 7, 12, 13]).get false (by decide) (by decide) (by exact @c0567c7c4c318a5ac) (by decide)

theorem c4a7e5d06af9e7382 : Universal (edge cd3ed727ee79bc21b) 22 :=
  combine_pieces cd3ed727ee79bc21b c7632848a24ec0feb ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12, .inl 13]).get
    22 4 (by exact @c76abbceca725bee4) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c914750cb40c6d9ca : Rule (edge c977bab12b29fff7c) :=
  labelled_rule c977bab12b29fff7c c506505ea77394bb5 cd3ed727ee79bc21b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4a7e5d06af9e7382) (by decide) (by decide)

theorem cad98ec46d587d5e8 : Universal (edge c977bab12b29fff7c) 33 :=
  ScoreSeed.by_scores ([ca2b2c2626f206576, c914750cb40c6d9ca, cf08c0c3145585779] : List (Rule (edge c977bab12b29fff7c))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c977bab12b29fff7c) (E:=edge cc3079b2142d33bf8) (by decide) caf9d314bae499f4e (by decide))

theorem s22r2t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 2 0) 33 :=
  SingleCatalog.placed _ c977bab12b29fff7c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cad98ec46d587d5e8) (by decide)

theorem c38e5efb94818e4d3 : Universal (edge cc39ca34ad911c3e8) 24 :=
  LeafCertificates.relabel cc39ca34ad911c3e8 c038e5862fd5ab00c ([0, 1, 2, 3, 4, 8, 9, 10, 11, 5, 6, 7, 12, 13, 14]).get false (by decide) (by decide) (by exact @c4c68d69da91967fb) (by decide)

theorem c2a5be0017c2f4b78 : Universal (edge cb874c25934f956c6) 24 :=
  combine_pieces cb874c25934f956c6 cc39ca34ad911c3e8 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @c38e5efb94818e4d3) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def ce9c8fa1405431e09 : Rule (edge c81b63ff804dc8837) :=
  labelled_rule c81b63ff804dc8837 c506505ea77394bb5 cb874c25934f956c6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c2a5be0017c2f4b78) (by decide) (by decide)

theorem c363e10d3e961836b : Universal (edge c81b63ff804dc8837) 35 :=
  ScoreSeed.by_scores ([c693f41d5ca66fe71, ce9c8fa1405431e09, c4b83999a05f49895] : List (Rule (edge c81b63ff804dc8837))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge c81b63ff804dc8837) (E:=edge cb95a459f85176ef1) (by decide) cb8d65484e44be4c9 (by decide))

theorem s22r3t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 3 0) 35 :=
  SingleCatalog.placed _ c81b63ff804dc8837 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c363e10d3e961836b) (by decide)

def c52b15257ef6a90fa : Rule (edge c1094746c0b0361ed) :=
  labelled_rule c1094746c0b0361ed c506505ea77394bb5 c31e85e734cbc8abb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c5fa4a68e7c49d491) (by decide) (by decide)

theorem c982de5c23bae3600 : Universal (edge c1094746c0b0361ed) 37 :=
  ScoreSeed.by_scores ([cba3cba57db294df9, c52b15257ef6a90fa, c4bc63dafff13b7a0] : List (Rule (edge c1094746c0b0361ed))).get 37 17 19 (by decide) (PortOrder.turn_middle (D:=edge c1094746c0b0361ed) (E:=edge c5f4112f35cdad358) (by decide) cf3868662e61a244c (by decide))

theorem s22r4t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 4 0) 37 :=
  SingleCatalog.placed _ c1094746c0b0361ed (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c982de5c23bae3600) (by decide)

theorem s22proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true r t)
    (29+2*r+2*t+s22cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s22cost r t)
  unfold s22cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s22r0t2 R ht
  exact s22tail r t _ (by omega) (by omega) R ht

noncomputable def s22 : SingleCatalog.Site :=
  ⟨"c16-028564465",c3bc113bda2ecbdfb,2,true,s22cost,1,s22cap,fun r t => by exact @s22proved r t⟩

theorem s23tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s23coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c3bc113bda2ecbdfb)) (p:=6) (edge cdd996fb7208bfbb2) {1} 3 ⟨s23labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cdd996fb7208bfbb2) {1} (by exact @cc9f06b14ae278a85)
    (by omega) (by decide) (fun h => by exact @s23pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s23r1t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 1 0) 31 :=
  SingleCatalog.placed _ ca40c8897f75ff71b (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c66312f69dca8cb66) (by decide)

theorem s23r2t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c977bab12b29fff7c (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cad98ec46d587d5e8) (by decide)

theorem s23r3t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 3 0) 35 :=
  SingleCatalog.placed _ c81b63ff804dc8837 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c363e10d3e961836b) (by decide)

theorem s23r4t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 4 0) 37 :=
  SingleCatalog.placed _ c1094746c0b0361ed (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c982de5c23bae3600) (by decide)

theorem s23proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true r t)
    (29+2*r+2*t+s23cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s23cost r t)
  unfold s23cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s23r0t2 R ht
  exact s23tail r t _ (by omega) (by omega) R ht

noncomputable def s23 : SingleCatalog.Site :=
  ⟨"c16-028564465",c3bc113bda2ecbdfb,6,true,s23cost,1,s23cap,fun r t => by exact @s23proved r t⟩

theorem s92pruned (j e : ℕ) (small : 12+j<20) (enough : s92coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c6ae7a28c4eb8f36d) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c05c9d74c38c34c96 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cc23333cb4e093e2e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb9684a1cc0c021bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cc8cab2c10ccc3cd9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce22b891a0d68c578 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c7416e200532a5af7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c75c499fc93733725 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c138f0e8ff81f7d95) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce69e4beb7d3152d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ca25f95cf0c138cad) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfd3921f0d1ff1c98 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c371ad6e23530ad73) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c57f07bee95200cf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf7615583a53b7b15) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c559d0095250c11e0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0800257d8782aecc) (by omega)

theorem s92tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s92coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c57235b4da823321c)) (p:=1) (edge c6ae7a28c4eb8f36d) {0} 3 ⟨s92labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c6ae7a28c4eb8f36d) {0} (by exact @c278a59912e614b08)
    (by omega) (by decide) (fun h => by exact @s92pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c3258c14597c85618 : Rule (edge cf769509529c51722) :=
  labelled_rule cf769509529c51722 c506505ea77394bb5 cf42df33fa0b59c91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c5e5a7d9e621b10f9) (by decide) (by decide)

theorem c90152d6ec45e31c8 : Universal (edge cf769509529c51722) 14 :=
  by_window ([c26200cb27909bf7f, cadafe7c5e96595bd, c3258c14597c85618] : List (Rule (edge cf769509529c51722))).get 14 0 7 (by decide) (by decide)

def c4ecb29bea88df361 : Rule (edge c010633d8516d801e) :=
  labelled_rule c010633d8516d801e c506505ea77394bb5 cf769509529c51722 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c90152d6ec45e31c8) (by decide) (by decide)

theorem cfa799c753f87164a : Universal (edge c010633d8516d801e) 18 :=
  by_window ([cbd7da7c6740d4b1f, c4ecb29bea88df361] : List (Rule (edge c010633d8516d801e))).get 18 0 9 (by decide) (by decide)

def cfe3e5f9111d8727e : Rule (edge c3ee4b267a2f89d9e) :=
  labelled_rule c3ee4b267a2f89d9e c506505ea77394bb5 c010633d8516d801e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cfa799c753f87164a) (by decide) (by decide)

theorem c52caf3d5b5a3a7ad : Universal (edge c3ee4b267a2f89d9e) 20 :=
  ScoreSeed.by_scores ([c05d895f11c741963, c3efa68c4d100b9e8, cfe3e5f9111d8727e, cb5850ea354adb596] : List (Rule (edge c3ee4b267a2f89d9e))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge c3ee4b267a2f89d9e) (E:=edge c862b4d1a81348573) (by decide) cc6b7b4bce15a7cc2 (by decide))

theorem c242b4bde36ace1c5 : Universal (edge ccf2101357214bdb1) 20 :=
  combine_pieces ccf2101357214bdb1 c3ee4b267a2f89d9e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c52caf3d5b5a3a7ad) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c4bee16326cec23b1 : Rule (edge c29fab4c5fa56bb1d) :=
  labelled_rule c29fab4c5fa56bb1d c506505ea77394bb5 ccf2101357214bdb1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c242b4bde36ace1c5) (by decide) (by decide)

theorem ccd41e210b9674eba : Universal (edge c29fab4c5fa56bb1d) 26 :=
  ScoreSeed.by_scores ([c551611b24c4fa678, c4bee16326cec23b1, c98e2c80b31f95755] : List (Rule (edge c29fab4c5fa56bb1d))).get 26 11 17 (by decide) (PortOrder.turn_middle (D:=edge c29fab4c5fa56bb1d) (E:=edge c0328a5400fe474a0) (by decide) c1c1c64e9b22a54df (by decide))

def c27effe46cd9550bd : Rule (edge c57235b4da823321c) :=
  labelled_rule c57235b4da823321c c506505ea77394bb5 c29fab4c5fa56bb1d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ccd41e210b9674eba) (by decide) (by decide)

theorem c3070e60faac96eb5 : Universal (edge c57235b4da823321c) 29 :=
  ScoreSeed.by_scores ([c2252db91aa8c6eaa, cc3e77a6342ba91a4, c27effe46cd9550bd] : List (Rule (edge c57235b4da823321c))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c57235b4da823321c) (E:=edge c0f6b5e30c10b3ad5) (by decide) cfdb3c6a699b87b9b (by decide))

theorem s92r0t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 0 0) 29 :=
  SingleCatalog.placed _ c57235b4da823321c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c3070e60faac96eb5) (by decide)

theorem c96d4a4e02683bf71 : Universal (edge cf7b84f5c9bfc2803) 25 :=
  combine_pieces cf7b84f5c9bfc2803 c809039c9b383bff1 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13]).get
    25 2 (by exact @cc70b23399ea1bd4b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c85ff5b70362573b9 : Rule (edge cb423c6aa7523cb8c) :=
  labelled_rule cb423c6aa7523cb8c c506505ea77394bb5 cf7b84f5c9bfc2803 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c96d4a4e02683bf71) (by decide) (by decide)

theorem c9a6550d96ab16827 : Universal (edge cb423c6aa7523cb8c) 31 :=
  ScoreSeed.by_scores ([c0ae1492ea96e1d67, c937965d5027b6a68, c85ff5b70362573b9] : List (Rule (edge cb423c6aa7523cb8c))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge cb423c6aa7523cb8c) (E:=edge c200ae8d80b1a87c3) (by decide) c90ba30943a7ab3cc (by decide))

theorem s92r1t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 1 0) 31 :=
  SingleCatalog.placed _ cb423c6aa7523cb8c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c9a6550d96ab16827) (by decide)

theorem c75248b87be861f9c : Universal (edge c2d420046177f4081) 26 :=
  combine_pieces c2d420046177f4081 c9b69001e65db2319 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14]).get
    26 2 (by exact @cafc97e69341523ec) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cb3ca6de8c0ba8a28 : Rule (edge cfd5632afbfb9d2ce) :=
  labelled_rule cfd5632afbfb9d2ce c506505ea77394bb5 c2d420046177f4081 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c75248b87be861f9c) (by decide) (by decide)

theorem c8f7deeae16fad850 : Universal (edge cfd5632afbfb9d2ce) 33 :=
  ScoreSeed.by_scores ([cf3c432cdbf2b94f1, cddb73727419030d1, cb3ca6de8c0ba8a28] : List (Rule (edge cfd5632afbfb9d2ce))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge cfd5632afbfb9d2ce) (E:=edge c843a0318e27f272d) (by decide) c94b403731c88b51a (by decide))

theorem s92r2t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 2 0) 33 :=
  SingleCatalog.placed _ cfd5632afbfb9d2ce (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c8f7deeae16fad850) (by decide)

theorem c7f7922c766ce0b92 : Universal (edge cde814be571efc885) 28 :=
  combine_pieces cde814be571efc885 cdb19de6beed30712 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14, .inl 15]).get
    28 2 (by exact @cb7566a9fe6cbb179) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c318a954fb74b0185 : Rule (edge ca589154ad16f7fca) :=
  labelled_rule ca589154ad16f7fca c506505ea77394bb5 cde814be571efc885 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c7f7922c766ce0b92) (by decide) (by decide)

theorem c4d20e9671beb6506 : Universal (edge ca589154ad16f7fca) 35 :=
  ScoreSeed.by_scores ([cbb5f94cd6df1f6c8, c2382b767a8552e73, c318a954fb74b0185] : List (Rule (edge ca589154ad16f7fca))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge ca589154ad16f7fca) (E:=edge cafa7a8af693e07aa) (by decide) ccde27c9ea6648c4f (by decide))

theorem s92r3t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 3 0) 35 :=
  SingleCatalog.placed _ ca589154ad16f7fca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4d20e9671beb6506) (by decide)

def cb8584487851f02d7 : Rule (edge cd596058f63650e42) :=
  labelled_rule cd596058f63650e42 c333a878e83ea8d96 ce95fa183dbb63874 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c32efe135a991f041) (by decide) (by decide)

theorem c9dbb0ed460b60e5b : Universal (edge c10afcf513eaf5af6) 19 :=
  LeafCertificates.relabel c10afcf513eaf5af6 c73e37a76cc883430 ([1, 0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c144ef7b7ac46cd01) (by decide)

def c54ac8b7c90dee920 : Rule (edge c34c653e42a60e923) :=
  labelled_rule c34c653e42a60e923 c506505ea77394bb5 c10afcf513eaf5af6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9dbb0ed460b60e5b) (by decide) (by decide)

theorem c2bc542338d9a6ebf : Universal (edge c34c653e42a60e923) 21 :=
  ScoreSeed.by_scores ([c901ff35fbac148d8, c041c08ef3fdbc11a, c54ac8b7c90dee920, c0df52fd4d95ef7b6] : List (Rule (edge c34c653e42a60e923))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge c34c653e42a60e923) (E:=edge c4bac7df09c7c446f) (by decide) cc16de30e221876fe (by decide))

theorem c2586b4bf39d15c04 : Universal (edge ca637b248199ef294) 21 :=
  combine_pieces ca637b248199ef294 c34c653e42a60e923 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12]).get
    21 2 (by exact @c2bc542338d9a6ebf) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c680640fdb96cb0f6 : Rule (edge c8e2bd6d8ac3ffc99) :=
  labelled_rule c8e2bd6d8ac3ffc99 c506505ea77394bb5 ca637b248199ef294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c2586b4bf39d15c04) (by decide) (by decide)

theorem c3e8fef0c3b221d65 : Universal (edge c8e2bd6d8ac3ffc99) 28 :=
  ScoreSeed.by_scores ([cbc16a4146aa97492, c680640fdb96cb0f6, c207730d832042376] : List (Rule (edge c8e2bd6d8ac3ffc99))).get 28 12 18 (by decide) (PortOrder.turn_middle (D:=edge c8e2bd6d8ac3ffc99) (E:=edge c968442cd5ff7f6c6) (by decide) c92d9db9404301d59 (by decide))

def cda3d8e442aba3f2a : Rule (edge cd596058f63650e42) :=
  labelled_rule cd596058f63650e42 c506505ea77394bb5 c8e2bd6d8ac3ffc99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c3e8fef0c3b221d65) (by decide) (by decide)

theorem cfa0aa9b0be111d21 : Universal (edge cd596058f63650e42) 31 :=
  ScoreSeed.by_scores ([c9e12729ee93cf923, cb8584487851f02d7, cda3d8e442aba3f2a] : List (Rule (edge cd596058f63650e42))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge cd596058f63650e42) (E:=edge c540d26012fb52da7) (by decide) c46d1b430b92cc96d (by decide))

theorem s92r0t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 0 1) 31 :=
  SingleCatalog.placed _ cd596058f63650e42 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cfa0aa9b0be111d21) (by decide)

def c231059c01cfd9506 : Rule (edge c80150c255c61bf43) :=
  labelled_rule c80150c255c61bf43 c4038fb9b25c265fd ce95fa183dbb63874 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c32efe135a991f041) (by decide) (by decide)

def c5f0aa65b14cb1efc : Rule (edge ca2340dde831e5ed5) :=
  labelled_rule ca2340dde831e5ed5 c4038fb9b25c265fd cf5e2165c136d6980 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @c6aa97881b92e3a9c) (by decide) (by decide)

theorem c2e69edabedff7bd8 : Universal (edge c5f3803c62e7b8ad1) 22 :=
  combine_pieces c5f3803c62e7b8ad1 c34041b5c87bba4f3 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inl 12, .inl 13]).get
    22 2 (by exact @c43b4c364d6b8dd02) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3a5eba0103a30d48 : Rule (edge ca2340dde831e5ed5) :=
  labelled_rule ca2340dde831e5ed5 c506505ea77394bb5 c5f3803c62e7b8ad1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c2e69edabedff7bd8) (by decide) (by decide)

theorem ce835ba90a9322737 : Universal (edge ca2340dde831e5ed5) 29 :=
  ScoreSeed.by_scores ([c83af175702a40280, c5f0aa65b14cb1efc, c3a5eba0103a30d48] : List (Rule (edge ca2340dde831e5ed5))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge ca2340dde831e5ed5) (E:=edge c3243a7926c66e5a9) (by decide) c48c873ec80112ab1 (by decide))

def cad11a5714bb8e5ed : Rule (edge c80150c255c61bf43) :=
  labelled_rule c80150c255c61bf43 c506505ea77394bb5 ca2340dde831e5ed5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @ce835ba90a9322737) (by decide) (by decide)

theorem c6d12020516a2e60d : Universal (edge c80150c255c61bf43) 33 :=
  ScoreSeed.by_scores ([c42268b7284c9f69a, c231059c01cfd9506, cad11a5714bb8e5ed] : List (Rule (edge c80150c255c61bf43))).get 33 15 19 (by decide) c49c9432e7272b23d

theorem s92r1t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 1 1) 33 :=
  SingleCatalog.placed _ c80150c255c61bf43 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c6d12020516a2e60d) (by decide)

def c28b9e0e7032451c6 : Rule (edge cb496bfbe92940c81) :=
  labelled_rule cb496bfbe92940c81 c23c160a343dda29e ce95fa183dbb63874 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c32efe135a991f041) (by decide) (by decide)

theorem c97d60aae9a3878bb : Universal (edge c4bcdd1a72019b270) 26 :=
  combine_pieces c4bcdd1a72019b270 c60ecea8afd8ae37e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @cb62080ccb3c55b9d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c74456f51df713591 : Rule (edge cb496bfbe92940c81) :=
  labelled_rule cb496bfbe92940c81 c506505ea77394bb5 c4bcdd1a72019b270 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c97d60aae9a3878bb) (by decide) (by decide)

theorem c450abaafa0d65e3c : Universal (edge cb496bfbe92940c81) 35 :=
  ScoreSeed.by_scores ([c3124557a6d564a5a, c28b9e0e7032451c6, c74456f51df713591] : List (Rule (edge cb496bfbe92940c81))).get 35 16 19 (by decide) c7d5c492322dde5a3

theorem s92r2t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 2 1) 35 :=
  SingleCatalog.placed _ cb496bfbe92940c81 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c450abaafa0d65e3c) (by decide)

def c495608475798342b : Rule (edge ccb48e11a6f2097ae) :=
  labelled_rule ccb48e11a6f2097ae c318e866e782d32cc c0e374b4b454f1eb2 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 20 (by exact @cdc2b1b079392c4a9) (by exact @ce2fbf03bf181a6c1) (by decide) (by decide)

def cad2947b56fd2d554 : Rule (edge c8ccb0781da2b8cee) :=
  labelled_rule c8ccb0781da2b8cee c4781a4657d72e7b6 c0e374b4b454f1eb2 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @ce2fbf03bf181a6c1) (by decide) (by decide)

def c3ac3e8fc87158d1f : Rule (edge c73ee608366e7c3db) :=
  labelled_rule c73ee608366e7c3db c506505ea77394bb5 c0e374b4b454f1eb2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce2fbf03bf181a6c1) (by decide) (by decide)

def c99d6130dd987e37b : Rule (edge c73ee608366e7c3db) :=
  labelled_rule c73ee608366e7c3db c333a878e83ea8d96 cc48aa8d368a5d3a6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c8c636aa5141807ad) (by decide) (by decide)

theorem ca471528c259ff3b3 : Universal (edge c73ee608366e7c3db) 26 :=
  ScoreSeed.by_scores ([cc1692d092e2e2b3d, c3ac3e8fc87158d1f, c99d6130dd987e37b] : List (Rule (edge c73ee608366e7c3db))).get 26 11 17 (by decide) (PortOrder.turn_middle (D:=edge c73ee608366e7c3db) (E:=edge c5ce5ae9f91897ad4) (by decide) c83d09cbb5be56266 (by decide))

def c3684032471579ae8 : Rule (edge c8ccb0781da2b8cee) :=
  labelled_rule c8ccb0781da2b8cee c506505ea77394bb5 c73ee608366e7c3db ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ca471528c259ff3b3) (by decide) (by decide)

theorem cd54422553be81d1d : Universal (edge c8ccb0781da2b8cee) 28 :=
  ScoreSeed.by_scores ([ccc96a6bad961d5e4, cad2947b56fd2d554, c3684032471579ae8] : List (Rule (edge c8ccb0781da2b8cee))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge c8ccb0781da2b8cee) (E:=edge c61590e1b37da85af) (by decide) c4397950dcdf74b23 (by decide))

def c65926fc539c5fd13 : Rule (edge ccb48e11a6f2097ae) :=
  labelled_rule ccb48e11a6f2097ae c506505ea77394bb5 c8ccb0781da2b8cee ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cd54422553be81d1d) (by decide) (by decide)

theorem c99cecafd5d1cba8c : Universal (edge ccb48e11a6f2097ae) 30 :=
  ScoreSeed.by_scores ([c3d532eadedba6e6c, c495608475798342b, c65926fc539c5fd13] : List (Rule (edge ccb48e11a6f2097ae))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge ccb48e11a6f2097ae) (E:=edge c4ee0e418bf9ef70b) (by decide) c02f9a10a62c97633 (by decide))

def c8e701750b681cb32 : Rule (edge cd45841132a5a38f3) :=
  labelled_rule cd45841132a5a38f3 c506505ea77394bb5 ccb48e11a6f2097ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @c99cecafd5d1cba8c) (by decide) (by decide)

theorem cf8393034203fc2eb : Universal (edge cd45841132a5a38f3) 33 :=
  PortOrder.by_crossing ([c8e701750b681cb32] : List (Rule (edge cd45841132a5a38f3))).get ([cd0b6ffa1101f59ef, c5875a6d246c7058b] : List (PortOrder.Rule (edge cd45841132a5a38f3))).get 33 16 (by decide) (by decide) (by decide)

theorem s92r0t2 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true 0 2) 33 :=
  SingleCatalog.placed _ cd45841132a5a38f3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf8393034203fc2eb) (by decide)

theorem s92proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c57235b4da823321c) 1 true r t)
    (29+2*r+2*t+s92cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c57235b4da823321c) 1 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s92cost r t)
  unfold s92cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s92r0t2 R ht
  exact s92tail r t _ (by omega) (by omega) R ht

noncomputable def s92 : SingleCatalog.Site :=
  ⟨"c16-226807568",c57235b4da823321c,1,true,s92cost,1,s92cap,fun r t => by exact @s92proved r t⟩

theorem s93pruned (j e : ℕ) (small : 12+j<20) (enough : s93coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c6ae7a28c4eb8f36d) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c05c9d74c38c34c96 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cc23333cb4e093e2e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb9684a1cc0c021bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cc8cab2c10ccc3cd9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c73ee608366e7c3db (Sum.elim (Option.elim · 1 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca471528c259ff3b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c75c499fc93733725 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c138f0e8ff81f7d95) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce69e4beb7d3152d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ca25f95cf0c138cad) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfd3921f0d1ff1c98 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c371ad6e23530ad73) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c57f07bee95200cf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf7615583a53b7b15) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c559d0095250c11e0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0800257d8782aecc) (by omega)

theorem s93tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s93coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c57235b4da823321c)) (p:=5) (edge c6ae7a28c4eb8f36d) {0} 3 ⟨s93labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c6ae7a28c4eb8f36d) {0} (by exact @c278a59912e614b08)
    (by omega) (by decide) (fun h => by exact @s93pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s93r0t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 0 0) 29 :=
  SingleCatalog.placed _ c57235b4da823321c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c3070e60faac96eb5) (by decide)

theorem s93r1t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 1 0) 31 :=
  SingleCatalog.placed _ cb423c6aa7523cb8c (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c9a6550d96ab16827) (by decide)

theorem s93r2t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 2 0) 33 :=
  SingleCatalog.placed _ cfd5632afbfb9d2ce (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c8f7deeae16fad850) (by decide)

theorem s93r3t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 3 0) 35 :=
  SingleCatalog.placed _ ca589154ad16f7fca (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4d20e9671beb6506) (by decide)

theorem s93r0t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 0 1) 31 :=
  SingleCatalog.placed _ cd596058f63650e42 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cfa0aa9b0be111d21) (by decide)

theorem s93r1t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 1 1) 33 :=
  SingleCatalog.placed _ c80150c255c61bf43 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c6d12020516a2e60d) (by decide)

theorem s93r2t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 2 1) 35 :=
  SingleCatalog.placed _ cb496bfbe92940c81 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c450abaafa0d65e3c) (by decide)

theorem s93r0t2 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true 0 2) 33 :=
  SingleCatalog.placed _ cd45841132a5a38f3 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf8393034203fc2eb) (by decide)

theorem s93proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c57235b4da823321c) 5 true r t)
    (29+2*r+2*t+s93cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c57235b4da823321c) 5 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s93cost r t)
  unfold s93cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s93r0t2 R ht
  exact s93tail r t _ (by omega) (by omega) R ht

noncomputable def s93 : SingleCatalog.Site :=
  ⟨"c16-226807568",c57235b4da823321c,5,true,s93cost,1,s93cap,fun r t => by exact @s93proved r t⟩

theorem s94pruned (j e : ℕ) (small : 12+j<20) (enough : s94coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c6ae7a28c4eb8f36d) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c05c9d74c38c34c96 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cc23333cb4e093e2e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb9684a1cc0c021bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cc8cab2c10ccc3cd9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c73ee608366e7c3db (Sum.elim (Option.elim · 1 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca471528c259ff3b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c75c499fc93733725 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c138f0e8ff81f7d95) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce69e4beb7d3152d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ca25f95cf0c138cad) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfd3921f0d1ff1c98 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c371ad6e23530ad73) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c57f07bee95200cf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf7615583a53b7b15) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c559d0095250c11e0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0800257d8782aecc) (by omega)

theorem s94tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s94coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c57235b4da823321c)) (p:=9) (edge c6ae7a28c4eb8f36d) {0} 3 ⟨s94labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c6ae7a28c4eb8f36d) {0} (by exact @c278a59912e614b08)
    (by omega) (by decide) (fun h => by exact @s94pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s94r0t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c57235b4da823321c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c3070e60faac96eb5) (by decide)

theorem s94r1t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 1 0) 31 :=
  SingleCatalog.placed _ cb423c6aa7523cb8c (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c9a6550d96ab16827) (by decide)

theorem s94r2t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 2 0) 33 :=
  SingleCatalog.placed _ cfd5632afbfb9d2ce (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c8f7deeae16fad850) (by decide)

theorem s94r3t0 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 3 0) 35 :=
  SingleCatalog.placed _ ca589154ad16f7fca (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4d20e9671beb6506) (by decide)

theorem s94r0t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 0 1) 31 :=
  SingleCatalog.placed _ cd596058f63650e42 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cfa0aa9b0be111d21) (by decide)

theorem s94r1t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c80150c255c61bf43 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c6d12020516a2e60d) (by decide)

theorem s94r2t1 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 2 1) 35 :=
  SingleCatalog.placed _ cb496bfbe92940c81 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c450abaafa0d65e3c) (by decide)

theorem s94r0t2 : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true 0 2) 33 :=
  SingleCatalog.placed _ cd45841132a5a38f3 (Sum.elim (Sum.elim ([0, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf8393034203fc2eb) (by decide)

theorem s94proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c57235b4da823321c) 9 true r t)
    (29+2*r+2*t+s94cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c57235b4da823321c) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s94cost r t)
  unfold s94cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s94r0t2 R ht
  exact s94tail r t _ (by omega) (by omega) R ht

noncomputable def s94 : SingleCatalog.Site :=
  ⟨"c16-226807568",c57235b4da823321c,9,true,s94cost,1,s94cap,fun r t => by exact @s94proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

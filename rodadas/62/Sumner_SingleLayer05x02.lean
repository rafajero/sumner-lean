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
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x04

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c737b7c4883e7b07a : Rule (edge cdb6375898a05e28d) :=
  labelled_rule cdb6375898a05e28d c506505ea77394bb5 c5e06240f13fb041d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c385e86f3d0e9a01b) (by decide) (by decide)

def cf347a21b7b16ce2f : Rule (edge cc35cfd44b9040b1e) :=
  labelled_rule cc35cfd44b9040b1e c7f26bb9220e70106 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 16 (by exact @ccc703347109a2ab0) (by exact @c4782502162e74c29) (by decide) (by decide)

def c26d9bb0999d9296b : Rule (edge c0658b5627471f947) :=
  labelled_rule c0658b5627471f947 c7517c4eb6b9365ab cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 16 (by exact @c33502228f278a7e3) (by exact @c4782502162e74c29) (by decide) (by decide)

def c1caa33b144743297 : Rule (edge c0791b272b8afeed3) :=
  labelled_rule c0791b272b8afeed3 c69d8d0d152c89ee5 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 16 (by exact @cc9f72d394a53c4be) (by exact @c4782502162e74c29) (by decide) (by decide)

theorem c9bcf3ea589fa3f9a : Universal (edge c3d3ea2b1e5cf9ba0) 21 :=
  combine_pieces c3d3ea2b1e5cf9ba0 cc75d4a35d0cdd7f6 caa11799c3a688485 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @c2a80cc858f0d06cc) (by exact @c161b267a452d3867) (by decide) (by decide)

def cd9ce068c6e8cf40d : Rule (edge cc4001978e34f18dd) :=
  labelled_rule cc4001978e34f18dd c014a5221047c15a2 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 16 (by exact @cc8b27ec988f3f5f0) (by exact @c4782502162e74c29) (by decide) (by decide)

def cbb348b7ed22b4330 : Rule (edge cc474fad04253c4fe) :=
  labelled_rule cc474fad04253c4fe c506505ea77394bb5 cac12425dd4e63d48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cdc66f3ecbaf846e1) (by decide) (by decide)

def c9fd770a20865a9bc : Rule (edge c95da19c4fa4ccf22) :=
  labelled_rule c95da19c4fa4ccf22 cab09b8411fb99fe2 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 16 (by exact @c30a81c0e10b8ef08) (by exact @c4782502162e74c29) (by decide) (by decide)

def c3003c8abe879f2ef : Rule (edge ce5142f439398e627) :=
  labelled_rule ce5142f439398e627 ca282e1e1c9e3dbd2 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 16 (by exact @cc5ecbedd8b054a9b) (by exact @c4782502162e74c29) (by decide) (by decide)

def caecd4b8d3b87895e : Rule (edge c02c67f28eb51499f) :=
  labelled_rule c02c67f28eb51499f c7ee418bb889beef0 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 16 (by exact @cb03968306f208b9c) (by exact @c4782502162e74c29) (by decide) (by decide)

def ccf1094d68cb8a4c8 : Rule (edge c6bccf61843999a6a) :=
  labelled_rule c6bccf61843999a6a c52f71ffa3a6dcd08 cafe2efcef4547cd6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 16 (by exact @cbfca1ddaeeb0cd98) (by exact @c4782502162e74c29) (by decide) (by decide)

def c777ffb53d1b8f136 : Rule (edge ce29b1ce69f361975) :=
  labelled_rule ce29b1ce69f361975 c506505ea77394bb5 c9a6d463b15ce7919 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c3fd7f014fe590ea4) (by decide) (by decide)

def cd9204c60651872f1 : Rule (edge cc3b54071c4477cf9) :=
  labelled_rule cc3b54071c4477cf9 c506505ea77394bb5 c16ac9ee289d4111a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c95a67d97a47a3455) (by decide) (by decide)

theorem c9f664c066aba7b4b : Universal (edge c91b367358a3b80f4) 18 :=
  ScoreSeed.by_scores ([cdd3836ee32325d73, c8c538238aeff1d20] : List (Rule (edge c91b367358a3b80f4))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge c91b367358a3b80f4) (E:=edge cb486e93e2f3f7934) (by decide) c916c7d2e5ae18028 (by decide))

theorem c03d7d814a2542ae3 : Universal (edge c80e2b7cd0aaf03bc) 20 :=
  combine_pieces c80e2b7cd0aaf03bc c07d00477c1a7133f caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @ce10d449e457163e9) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c04efed5d47f26464 : Universal (edge c166caf9aabb4161d) 22 :=
  combine_pieces c166caf9aabb4161d cbc02c441613ab9bc caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 6 (by exact @cc13b5072895b2b6b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem ce73e0df08d39629f : Universal (edge c45435838b452b316) 24 :=
  combine_pieces c45435838b452b316 c231a4d766aae8533 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 6 (by exact @c7d5ebe00a8fe6aec) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c24ec8660bc9901ee : Universal (edge c97243c089f87a6cc) 22 :=
  combine_pieces c97243c089f87a6cc cc75d4a35d0cdd7f6 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 13 (by exact @c2a80cc858f0d06cc) (by exact @c1d56350a6516260d) (by decide) (by decide)

def c12968a2b681547be : Rule (edge c2c6b5299d62ce22e) :=
  labelled_rule c2c6b5299d62ce22e c506505ea77394bb5 cd95e7f62874f972c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cceb7dfdb41b72a7e) (by decide) (by decide)

def ce6e2ddaaf823a2d3 : Rule (edge c268229b1102453a8) :=
  labelled_rule c268229b1102453a8 c0455eb84f8c9e22b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @cbcd2514398d0678b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca8ff6e9040b20b27 : Rule (edge c02b32a64bd0c1aa9) :=
  labelled_rule c02b32a64bd0c1aa9 c45ed36c5632d92ae cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @c19b8117560ea3f80) (by exact @c0c476df98893d82f) (by decide) (by decide)

noncomputable def c8b8a1e05e66d185e : PortOrder.Rule (edge c02b32a64bd0c1aa9) :=
  PortOrder.labelled c02b32a64bd0c1aa9 (PortOrder.four 0 4 16 0) (PortOrder.four 0 6 19 0) (PortOrder.four 0 22 19 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c5b187d3a2fb1b44e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c5b187d3a2fb1b44e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c8cd866c4a436a1b4) (by exact @c7227043c9b76d235))
    c642cef5393e1fd0c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02b32a64bd0c1aa9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c5b187d3a2fb1b44e c506505ea77394bb5) p)) (c642cef5393e1fd0c e.1) (c642cef5393e1fd0c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c7ea7f7ff7d9ed187 : Universal (edge c7fa53f236abaec56) 11 :=
  LeafCertificates.relabel c7fa53f236abaec56 cac12425dd4e63d48 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cdc66f3ecbaf846e1) (by decide)

def c19d2f3121020c4e6 : Rule (edge cafaecc383201d927) :=
  labelled_rule cafaecc383201d927 c35eb657239a9c84f c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @ca5d251e7cd55d644) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7e5370974d5e8321 : Rule (edge c4b9640dc9fe1193a) :=
  labelled_rule c4b9640dc9fe1193a c0becbeb58a2c1196 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @ca9fc8d573d52ff47) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc10890a5779135c0 : Universal (edge cd94994eb4a517620) 22 :=
  combine_pieces cd94994eb4a517620 cc30a472019852026 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 13 (by exact @cd72cbd08216746e5) (by exact @c1d56350a6516260d) (by decide) (by decide)

def cb757cceb90125dc7 : Rule (edge c0e01746bd7359f62) :=
  labelled_rule c0e01746bd7359f62 c506505ea77394bb5 cd30f22a19ceab3a9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c522d62517433346b) (by decide) (by decide)

def c789c74e6b62a302b : Rule (edge c0d3ce386c53cb1bc) :=
  labelled_rule c0d3ce386c53cb1bc c364625340dd00cdd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @c78bb7589321a89ad) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbfa1ad03c04b2954 : Rule (edge c0d3ce386c53cb1bc) :=
  labelled_rule c0d3ce386c53cb1bc c8fc51f7eb37c7936 c2780b3d94671fa19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c9d484b94889516dd) (by decide) (by decide)

noncomputable def c385e3c4a577f198f : PortOrder.Rule (edge c7ed18f262bb4b2bd) :=
  PortOrder.labelled c7ed18f262bb4b2bd (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c8ea43cb8f54bcf92 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c8ea43cb8f54bcf92 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @ccc4fa22c70714c61) (by exact @c7227043c9b76d235))
    c00fb1b1fcfabdb12 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7ed18f262bb4b2bd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c8ea43cb8f54bcf92 c506505ea77394bb5) p)) (c00fb1b1fcfabdb12 e.1) (c00fb1b1fcfabdb12 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c6f0fccb8ea4ff39a : Rule (edge cd78b038c7d80cdc5) :=
  labelled_rule cd78b038c7d80cdc5 c0cb2e2f81561dc42 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c92ee5e589be9082c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce433806af3e5f57b : Rule (edge cf4461e82c1791da7) :=
  labelled_rule cf4461e82c1791da7 c55201d7b254b1fce c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @caa5bac0856f4e4b2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7f990d0adc03673f : Universal (edge cc5e6d5a8496cfbcf) 22 :=
  combine_pieces cc5e6d5a8496cfbcf cdac106a72b4a8fbf c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 13 (by exact @ccadd728ca4a1a513) (by exact @c1d56350a6516260d) (by decide) (by decide)

theorem c3b7eb23a851e1642 : Universal (edge ca98f73fe86eda3c2) 17 :=
  combine_pieces ca98f73fe86eda3c2 cdac106a72b4a8fbf cbfa326a20acdc113 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @ccadd728ca4a1a513) (by exact @c880defba1914d60c) (by decide) (by decide)

def c493042637d2eec3c : Rule (edge c3f0ef14818b3e1b9) :=
  labelled_rule c3f0ef14818b3e1b9 c506505ea77394bb5 c9efec711bb2399ff ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cdf4f47c9037379a3) (by decide) (by decide)

theorem c615030b92bd6ff0b : Universal (edge c58a0d8d3828345d8) 21 :=
  LeafCertificates.relabel c58a0d8d3828345d8 c0cb2e2f81561dc42 ([8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 12, 11, 10, 15, 16, 13, 14, 17]).get true (by decide) (by decide) (by exact @c92ee5e589be9082c) (by decide)

def cae339fefb0fd65a8 : Rule (edge ceca171e62d288079) :=
  labelled_rule ceca171e62d288079 c506505ea77394bb5 c41256c58263ea931 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cdf8ab0410d534937) (by decide) (by decide)

def c2fa8927497ad2289 : Rule (edge ceca171e62d288079) :=
  labelled_rule ceca171e62d288079 c40f27877076ad37a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @ccb1c5441d4c6006b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c01a18870afaab02c : Universal (edge c274f179ed8e609a4) 24 := by
  intro V _ R law room; exact single cc42600576e0154f6 R law (by change 24≤_; omega)

def c6983c9bb74244032 : Rule (edge ccb81712efeb11758) :=
  labelled_rule ccb81712efeb11758 c506505ea77394bb5 c38b867588fc1855d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cc3d91f52dc3426ef) (by decide) (by decide)

def cde41e7ac3e027744 : Rule (edge ccb81712efeb11758) :=
  labelled_rule ccb81712efeb11758 c7fad7dbefe3c57fe c7e393f31fca1f38e ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @c4e779bf0a02d3a83) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c56d29407440640bd : Rule (edge ccd86d1af521803a5) :=
  labelled_rule ccd86d1af521803a5 c506505ea77394bb5 c557b20970e4e8957 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c595fce30fd13c5d9) (by decide) (by decide)

def cae1237d589f14881 : Rule (edge ccd86d1af521803a5) :=
  labelled_rule ccd86d1af521803a5 c2173d6f991883e70 c7e393f31fca1f38e ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c7296313d02fa6288) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c607673e3f5962ab7 : Rule (edge ca1ac06c79c3314fb) :=
  labelled_rule ca1ac06c79c3314fb c506505ea77394bb5 c066bd71c73091c65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4005a893247fa79f) (by decide) (by decide)

def c129252a2435dacd3 : Rule (edge ca1ac06c79c3314fb) :=
  labelled_rule ca1ac06c79c3314fb c3e2bf66ed6b41059 c7e393f31fca1f38e ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 19 (by exact @ce785ef0f05a6bdac) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c77e877b1cf8f3d67 : Rule (edge c15908ae6848d2539) :=
  labelled_rule c15908ae6848d2539 cea7eeffc07e6236a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c0abccc74a630d516) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca17e229e425d91aa : Universal (edge c0c99d5c811e5152c) 17 :=
  combine_pieces c0c99d5c811e5152c c552f12ec5fb9408e caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c3a01cb40fe77e2dc) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c9cb6867c95e60ca2 : Rule (edge c2a275066a0bc31f9) :=
  labelled_rule c2a275066a0bc31f9 cf36f87bca8c9d0fe c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c06d1832de26645a9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb98b5b629e748314 : Universal (edge c9a1f75ecbd4f56d6) 19 :=
  combine_pieces c9a1f75ecbd4f56d6 c3e8bdbe7bf240bbe caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @c1e83dc01312c963d) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem cbf5fba94eafac61c : Universal (edge c5d3ba89352572986) 21 :=
  combine_pieces c5d3ba89352572986 c6beceded906bf7e8 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 6 (by exact @c3c17a9ea529a9a5c) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c294209527fb40ea9 : Rule (edge c4793e191b54b1fbd) :=
  labelled_rule c4793e191b54b1fbd c7517c4eb6b9365ab c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 19 (by exact @c33502228f278a7e3) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

theorem c013f5385c372c329 : Universal (edge c116d33ee3c03223b) 22 :=
  combine_pieces c116d33ee3c03223b c0c8e3f34e95c0edc caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c46f766591794c767) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def ca622e0933d31ccbc : Rule (edge ccaf4843d8cecaca7) :=
  labelled_rule ccaf4843d8cecaca7 c69d8d0d152c89ee5 c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @cc9f72d394a53c4be) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c8ef10e993195a48e : Rule (edge c1f572f441ebd59fa) :=
  labelled_rule c1f572f441ebd59fa c014a5221047c15a2 c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @cc8b27ec988f3f5f0) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c5eb236862d175ccc : Rule (edge c1b32239e44fba68c) :=
  labelled_rule c1b32239e44fba68c cc41115d31640a09c c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c531d89ddfd732936) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

noncomputable def c677f94fe2cf89d3f : PortOrder.Rule (edge c1b32239e44fba68c) :=
  PortOrder.labelled c1b32239e44fba68c (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 21 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c62467d18ede29b65 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c62467d18ede29b65 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c2e4f5c8549ed7bf9) (by exact @c7227043c9b76d235))
    ce9c57d7122fe83d1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1b32239e44fba68c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c62467d18ede29b65 c506505ea77394bb5) p)) (ce9c57d7122fe83d1 e.1) (ce9c57d7122fe83d1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c77a6a7e9a86b2d86 : Rule (edge ca6cd073026af7ccb) :=
  labelled_rule ca6cd073026af7ccb c45ed36c5632d92ae c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 19 (by exact @c19b8117560ea3f80) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

noncomputable def c702bce5466168715 : PortOrder.Rule (edge ca6cd073026af7ccb) :=
  PortOrder.labelled ca6cd073026af7ccb (PortOrder.four 0 4 16 0) (PortOrder.four 0 6 19 0) (PortOrder.four 0 22 19 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 cdad002334b760d87 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 cdad002334b760d87 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c1d26f665e7672b5c) (by exact @c7227043c9b76d235))
    c642cef5393e1fd0c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca6cd073026af7ccb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 cdad002334b760d87 c506505ea77394bb5) p)) (c642cef5393e1fd0c e.1) (c642cef5393e1fd0c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c76bffb3133bcedf5 : Rule (edge c1914b8d39b66de7f) :=
  labelled_rule c1914b8d39b66de7f c200aae1edf8af8ea c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c9739736a71030591) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccbe9d913ee944338 : Universal (edge c9f8f1c2f79546527) 18 :=
  combine_pieces c9f8f1c2f79546527 c53b4300778f31b6a caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @ce2c40b67415a7a3c) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c009e5ad6f45d8513 : Universal (edge c530b48084f5a5033) 20 :=
  combine_pieces c530b48084f5a5033 c1c8bbaa1fe7b7347 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @c1f40712c6772fc51) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c1a7b11df4c27ebcd : Rule (edge cff1bf9da3d511108) :=
  labelled_rule cff1bf9da3d511108 ca282e1e1c9e3dbd2 c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 19 (by exact @cc5ecbedd8b054a9b) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

theorem c919d0b5209cdd0e0 : Universal (edge c8895627912d3af9c) 22 :=
  combine_pieces c8895627912d3af9c ce871356247470d95 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c4dabb5335298ffaf) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cb7542bf5de4b1e3c : Rule (edge cd40e23f9516ffa10) :=
  labelled_rule cd40e23f9516ffa10 c7ee418bb889beef0 c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @cb03968306f208b9c) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

theorem c1a9f87d1932430de : Universal (edge cbb8625329412e70b) 21 :=
  combine_pieces cbb8625329412e70b cc30a472019852026 c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @cd72cbd08216746e5) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

def cd10a654b2f624534 : Rule (edge cbcba2a233b10ec71) :=
  labelled_rule cbcba2a233b10ec71 c7f27ef9b1f26ba5f c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @c5386fa7250073d7f) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c4d57b1e99de531e4 : Rule (edge ce9bae1ca547660d6) :=
  labelled_rule ce9bae1ca547660d6 c950e2680d78b690a c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 19 (by exact @c36c912e33654c194) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

noncomputable def c420b141f99a7f5ea : PortOrder.Rule (edge ce9bae1ca547660d6) :=
  PortOrder.labelled ce9bae1ca547660d6 (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 21 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c6171f2183f1869be c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c6171f2183f1869be c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @cab75d883d3eef121) (by exact @c7227043c9b76d235))
    ce9c57d7122fe83d1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce9bae1ca547660d6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c6171f2183f1869be c506505ea77394bb5) p)) (ce9c57d7122fe83d1 e.1) (ce9c57d7122fe83d1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c22ab93d9f893df4b : Universal (edge c33e0e86501bace03) 20 :=
  combine_pieces c33e0e86501bace03 c5deec50cfd77b389 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @c5f801c8acae3b355) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cf9a993da1c4abe73 : Rule (edge c7b55bc0fca1fa00e) :=
  labelled_rule c7b55bc0fca1fa00e c52f71ffa3a6dcd08 c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 19 (by exact @cbfca1ddaeeb0cd98) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

def c6e69b867e16007e2 : Rule (edge c8d5c7f6f49797f90) :=
  labelled_rule c8d5c7f6f49797f90 cb777d81dd698c9e0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c06dcc106bdd8e80d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd8ab123c82294ac1 : Rule (edge c6a92c7c1f4829b7d) :=
  labelled_rule c6a92c7c1f4829b7d ca36eeba79c54e3e2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c0a3cd4a1beaf93d4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8d97dd3ee5996556 : Rule (edge c8d5c7f6f49797f90) :=
  labelled_rule c8d5c7f6f49797f90 c2be4a491bcf37cda c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @c3c9adf61a4170915) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

theorem ce155e5bc60c15a51 : Universal (edge cdd6effe5d5f501db) 21 :=
  combine_pieces cdd6effe5d5f501db cdac106a72b4a8fbf c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @ccadd728ca4a1a513) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

def c568fafbb0c5722b1 : Rule (edge c315a8b6b41549999) :=
  labelled_rule c315a8b6b41549999 c506505ea77394bb5 c77cbd54d7135c75b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c9af325c30178cec0) (by decide) (by decide)

def c80aaf4bd02713d9c : Rule (edge cbc4ecf2b150b1c1a) :=
  labelled_rule cbc4ecf2b150b1c1a c0b149af1820c471a c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @cf7b5129eaf284fbc) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

theorem cdb51c52e2aab4bb1 : Universal (edge cc04010996db5219f) 15 :=
  LeafCertificates.relabel cc04010996db5219f cfd54b652b3e91ad2 ([8, 7, 6, 0, 9, 3, 2, 1, 10, 11, 4, 5, 12]).get true (by decide) (by decide) (by exact @ce7d3a883e980310d) (by decide)

def c7eb07ac5edbfc2f7 : Rule (edge cf13aedc6a4379da7) :=
  labelled_rule cf13aedc6a4379da7 c506505ea77394bb5 c02e2edf55db14a82 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c09ff31d65c978ae9) (by decide) (by decide)

def c0d8cd75ab3ef6335 : Rule (edge c3254c01fea9b134a) :=
  labelled_rule c3254c01fea9b134a cdc02e8a138f99634 c7e393f31fca1f38e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @ca56b91a581e8b1a1) (by exact @c2735cabdc3bfd4cb) (by decide) (by decide)

theorem ccbcac11fe1bc91e6 : Universal (edge c6446de05d2c67f02) 13 :=
  combine_pieces c6446de05d2c67f02 c0263fe2e556288ab c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @c8e004c9ddefc5753) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

noncomputable def c0a9fdb04abffc9e8 : PortOrder.Rule (edge ca61e215a6fbca37d) :=
  PortOrder.labelled ca61e215a6fbca37d (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c17f902d249816877 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c17f902d249816877 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cd161c98ff0541823) (by exact @c7227043c9b76d235))
    c0b460f17225cd170 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca61e215a6fbca37d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c17f902d249816877 c506505ea77394bb5) p)) (c0b460f17225cd170 e.1) (c0b460f17225cd170 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca96e6923c4e3bb1f : Universal (edge cc59d735b32b75a8d) 16 :=
  combine_pieces cc59d735b32b75a8d c5899820cb5795b50 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @c9079bf4e402fbff7) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c94bc579520a7c758 : Universal (edge c478d4899ec73ea13) 17 :=
  combine_pieces c478d4899ec73ea13 c7d5e995fb98292e8 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c15d5f7294192decc) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def ccbf0db333ad36d87 : Rule (edge c18480907fdbc23d3) :=
  labelled_rule c18480907fdbc23d3 c506505ea77394bb5 c1f0c7ba33858b762 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c1cc0ea64281172ab) (by decide) (by decide)

theorem c60efbf14166dfcf1 : Universal (edge c47ff515fca6334f8) 19 :=
  combine_pieces c47ff515fca6334f8 c12c3c2f80be300e2 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @caff28fc9fcee79c8) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem cf3f7e8865473d307 : Universal (edge c7f91bc12983fa425) 22 :=
  combine_pieces c7f91bc12983fa425 c69b5e50dc3b6ff13 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    22 5 (by exact @c7c06612692b008a9) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c8c34180a086d27f5 : Universal (edge ce0ab91d6563e7697) 22 :=
  combine_pieces ce0ab91d6563e7697 c69b5e50dc3b6ff13 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    22 6 (by exact @c7c06612692b008a9) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c955f8316deb6d200 : Universal (edge c500b3f8a73c04168) 22 :=
  combine_pieces c500b3f8a73c04168 c69b5e50dc3b6ff13 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    22 7 (by exact @c7c06612692b008a9) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem ccaf3233bdebe332a : Universal (edge cfecbe01aa2227ec2) 22 :=
  combine_pieces cfecbe01aa2227ec2 c69b5e50dc3b6ff13 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c7c06612692b008a9) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c1914d1c2e22ca074 : Universal (edge c925b130eeb818249) 22 :=
  combine_pieces c925b130eeb818249 c69b5e50dc3b6ff13 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @c7c06612692b008a9) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem c67773c16cdf5c195 : Universal (edge c0945f260d713f675) 17 :=
  combine_pieces c0945f260d713f675 cec7f2e58bbe3597c caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c4cf696abc5f0c8ec) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c9d388dc9c39c501f : Rule (edge c1dc981a3aee95fff) :=
  labelled_rule c1dc981a3aee95fff c506505ea77394bb5 c50b1b21c009a3d18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cb3f2d7af6b3010bd) (by decide) (by decide)

def cea93cbcf6aec31e4 : Rule (edge c62044e340c244226) :=
  labelled_rule c62044e340c244226 c506505ea77394bb5 cb55e2b56c7a9a928 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c3abd5b8e22d93059) (by decide) (by decide)

theorem c839778c1b27fad52 : Universal (edge cdaf4b9ff25eb3231) 17 :=
  combine_pieces cdaf4b9ff25eb3231 cc75d4a35d0cdd7f6 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c2a80cc858f0d06cc) (by exact @cf17b60b9293016ec) (by decide) (by decide)

noncomputable def c1fac44a08444a52f : PortOrder.Rule (edge c70cad6effaeaa9de) :=
  PortOrder.labelled c70cad6effaeaa9de (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 18 0) (PortOrder.four 0 21 18 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c06f20d061b36185f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c06f20d061b36185f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @cab496b461c94bceb) (by exact @c7227043c9b76d235))
    ce9c57d7122fe83d1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70cad6effaeaa9de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c06f20d061b36185f c506505ea77394bb5) p)) (ce9c57d7122fe83d1 e.1) (ce9c57d7122fe83d1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cb69c7fe8c4968f87 : Rule (edge c3d3316b825d3e44c) :=
  labelled_rule c3d3316b825d3e44c c45ed36c5632d92ae c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 19 (by exact @c19b8117560ea3f80) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

noncomputable def c086f1475d3cae617 : PortOrder.Rule (edge c3d3316b825d3e44c) :=
  PortOrder.labelled c3d3316b825d3e44c (PortOrder.four 0 4 16 0) (PortOrder.four 0 6 19 0) (PortOrder.four 0 22 19 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 cb5a3890017a16129 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 cb5a3890017a16129 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @cba3aa4958f45b6bb) (by exact @c7227043c9b76d235))
    c642cef5393e1fd0c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3d3316b825d3e44c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 cb5a3890017a16129 c506505ea77394bb5) p)) (c642cef5393e1fd0c e.1) (c642cef5393e1fd0c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8cf5a08d7470ce10 : Universal (edge c24dd51e5d4e83536) 13 :=
  LeafCertificates.relabel c24dd51e5d4e83536 c35eb657239a9c84f ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @ca5d251e7cd55d644) (by decide)

theorem c786cb43c78d65771 : Universal (edge c664d74c175dbfda9) 15 :=
  LeafCertificates.relabel c664d74c175dbfda9 c0becbeb58a2c1196 ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @ca9fc8d573d52ff47) (by decide)

theorem c2af0621e6846043d : Universal (edge c65f1e003a3db8553) 17 :=
  combine_pieces c65f1e003a3db8553 cc30a472019852026 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @cd72cbd08216746e5) (by exact @cf17b60b9293016ec) (by decide) (by decide)

noncomputable def c1a402407c2c63d49 : PortOrder.Rule (edge c45e948a770c1d2f0) :=
  PortOrder.labelled c45e948a770c1d2f0 (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 18 0) (PortOrder.four 0 21 18 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c723b8b6b2b747e55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c723b8b6b2b747e55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c09e78209190ffcf6) (by exact @c7227043c9b76d235))
    ce9c57d7122fe83d1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c45e948a770c1d2f0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c723b8b6b2b747e55 c506505ea77394bb5) p)) (ce9c57d7122fe83d1 e.1) (ce9c57d7122fe83d1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cdee0edde263bbe74 : Rule (edge c9bbb3bd48418958c) :=
  labelled_rule c9bbb3bd48418958c c506505ea77394bb5 cc480862dca1c737a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cd1968cafe545ce22) (by decide) (by decide)

def c9b619c1fa9875660 : Rule (edge c18ea845f7d8ce271) :=
  labelled_rule c18ea845f7d8ce271 c506505ea77394bb5 c856ced2b12d0fc55 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c65d1a57ed548613d) (by decide) (by decide)

def cb4fbf32d8667ecdd : Rule (edge cf8485021d3b5a168) :=
  labelled_rule cf8485021d3b5a168 c7801c1237d246478 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @cbdb3543622f83441) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce0f28de9ff55a3c0 : Universal (edge c42470a374f8bb1bd) 17 :=
  combine_pieces c42470a374f8bb1bd cdac106a72b4a8fbf c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @ccadd728ca4a1a513) (by exact @cf17b60b9293016ec) (by decide) (by decide)

def cfa33a21a0dd7b984 : Rule (edge cd0eec0b956fd8efd) :=
  labelled_rule cd0eec0b956fd8efd c506505ea77394bb5 c15733a20fdbb826b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c1a5530c7da8eee7a) (by decide) (by decide)

def c5400fd743df701df : Rule (edge cdbad7964d0951daf) :=
  labelled_rule cdbad7964d0951daf c506505ea77394bb5 c0b117ba11e5a5df7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5540cd6859ea694b) (by decide) (by decide)

theorem cc6a8d3d9d43d13f9 : Universal (edge c0455c42a06940b6c) 18 :=
  combine_pieces c0455c42a06940b6c c0b117ba11e5a5df7 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @c5540cd6859ea694b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c13f60ef6ac2edaa0 : Rule (edge c2f67719b800698d0) :=
  labelled_rule c2f67719b800698d0 c23c160a343dda29e cca98945906cd9cb6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @cc1ab5418d5f8d67e) (by decide) (by decide)

theorem c1c967d944b9e6756 : Universal (edge c55f430862aebae1c) 18 :=
  combine_pieces c55f430862aebae1c c0b117ba11e5a5df7 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @c5540cd6859ea694b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cbb98969c69a130c4 : Universal (edge cd069785ceff38a32) 18 :=
  combine_pieces cd069785ceff38a32 c0b117ba11e5a5df7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 3 (by exact @c5540cd6859ea694b) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c7ac66f38528a1f61 : Universal (edge c0e0f21684e89e1e5) 18 :=
  combine_pieces c0e0f21684e89e1e5 c0b117ba11e5a5df7 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c5540cd6859ea694b) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c2c1b9285b2e269db : Universal (edge c6a05f87912ba476a) 18 :=
  combine_pieces c6a05f87912ba476a c0b117ba11e5a5df7 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @c5540cd6859ea694b) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c0e9e4fe92f77a733 : Universal (edge c89401fd47e462ac2) 16 :=
  by_window ([ca53126dab7b7a04d] : List (Rule (edge c89401fd47e462ac2))).get 16 0 8 (by decide) (by decide)

def ca5d969915d96837d : Rule (edge c48fcb5cbdbc8db48) :=
  labelled_rule c48fcb5cbdbc8db48 c23c160a343dda29e c236cc7fef119623f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @c3eac7d81e22cfc6b) (by exact @c418ed5f68f345f0e) (by decide) (by decide)

def cccc6c125f8411e7c : Rule (edge c8bcea64d9e92a8eb) :=
  labelled_rule c8bcea64d9e92a8eb c23c160a343dda29e c1254f76b31c6c99a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c6039d3bb141cb887) (by decide) (by decide)

def c72b36641e113bee4 : Rule (edge c8bcea64d9e92a8eb) :=
  labelled_rule c8bcea64d9e92a8eb c318e866e782d32cc c0b117ba11e5a5df7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c5540cd6859ea694b) (by decide) (by decide)

theorem cf93c5435f5704aea : Universal (edge cdae562db2e485a76) 18 :=
  by_window ([ca0b2237bfb78dd57, cfa08d25f25ea1857, c8f798b2e0632b80d, c1fbaaa2ed59b31c2] : List (Rule (edge cdae562db2e485a76))).get 18 0 9 (by decide) (by decide)

def cc494d6913e8fc33f : Rule (edge c4730f61af091ed0d) :=
  labelled_rule c4730f61af091ed0d c23c160a343dda29e c443847d774b9c841 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 15 (by exact @c3eac7d81e22cfc6b) (by exact @c33cb90bcac9e4c33) (by decide) (by decide)

theorem ca313fc806d5661a9 : Universal (edge cf20bfcf1fdc316ea) 13 :=
  LeafCertificates.relabel cf20bfcf1fdc316ea c236cc7fef119623f ([0, 1, 2, 3, 4, 5, 6, 8, 9, 7]).get false (by decide) (by decide) (by exact @c418ed5f68f345f0e) (by decide)

def c2aacba089970b960 : Rule (edge cb2a2ca130f544ec8) :=
  labelled_rule cb2a2ca130f544ec8 c333a878e83ea8d96 c0b117ba11e5a5df7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 10), .inr (.inl 11), .inl 2]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c5540cd6859ea694b) (by decide) (by decide)

def c52df615909468566 : Rule (edge c6891465e8a64ded2) :=
  labelled_rule c6891465e8a64ded2 c23c160a343dda29e cc596a053478aa7bc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 17 (by exact @c3eac7d81e22cfc6b) (by exact @cfc113240268e9b30) (by decide) (by decide)

def cd05993fdebc0d935 : Rule (edge c7f48d7b81c67ea34) :=
  labelled_rule c7f48d7b81c67ea34 c4038fb9b25c265fd cc596a053478aa7bc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @cc08c759421f57f75) (by exact @cfc113240268e9b30) (by decide) (by decide)

def c829036fe04baa7eb : Rule (edge cb7d79537a71dd113) :=
  labelled_rule cb7d79537a71dd113 c333a878e83ea8d96 cc596a053478aa7bc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @cfc113240268e9b30) (by decide) (by decide)

def c25de811e226e0af2 : Rule (edge c427f2b3e2d95b0e8) :=
  labelled_rule c427f2b3e2d95b0e8 c23c160a343dda29e c09e6ce793c3d246a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @cfe2985cc5238ff2c) (by decide) (by decide)

theorem c8591d8620cc1754a : Universal (edge c0ec309e09043e3c6) 24 :=
  by_window ([c6d429717b5952c89, c205b6ffc00bd9f69] : List (Rule (edge c0ec309e09043e3c6))).get 24 0 8 (by decide) (by decide)

def c346d18372a0deadd : Rule (edge c94ad71f6e8c1ece8) :=
  labelled_rule c94ad71f6e8c1ece8 c506505ea77394bb5 c0aa477a8ffb5a27e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cc8fc0f6dc59fc11f) (by decide) (by decide)

theorem cf3f3626029b1c391 : Universal (edge c73ba478bfd5bd457) 12 :=
  combine_pieces c73ba478bfd5bd457 ca5c1a7a53ce9f3be c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 1 (by exact @c858640ded0610c00) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c8f1892b047facfec : Rule (edge cb07557dc15f181a5) :=
  labelled_rule cb07557dc15f181a5 c506505ea77394bb5 c17e8bf2d775a2c56 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ca4c4336592fa80e6) (by decide) (by decide)

def c803d910a7af2bcef : Rule (edge cbfb7561320a49b1c) :=
  labelled_rule cbfb7561320a49b1c c506505ea77394bb5 c1ac343faf2a63cb1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c0162baf81126fbbc) (by decide) (by decide)

def c852477d21b3e6c69 : Rule (edge c32b11e0acf1f62c9) :=
  labelled_rule c32b11e0acf1f62c9 c506505ea77394bb5 cdcf27d5caa04c7b9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cfaeb4282bca37ede) (by decide) (by decide)

def cb9eb2e182dce1888 : Rule (edge c156335959141815c) :=
  labelled_rule c156335959141815c c506505ea77394bb5 c6846cc26c550c46c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c63a9496c251ee276) (by decide) (by decide)

def cd773b4f9306aba7c : Rule (edge cc0d9b25723626873) :=
  labelled_rule cc0d9b25723626873 c2dff1cb8860a39ff c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 5 (by exact @ce4f9e5172ad02082) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c547ede830b9fa5b1 : Rule (edge c8274495e29ecdcee) :=
  labelled_rule c8274495e29ecdcee c2dff1cb8860a39ff c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @ce4f9e5172ad02082) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ca392633a120c0fb8 : Rule (edge c8d50d4c9498fa99f) :=
  labelled_rule c8d50d4c9498fa99f c2dff1cb8860a39ff c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @ce4f9e5172ad02082) (by exact @c23283b870e88006f) (by decide) (by decide)

def c5127301cf6e57ef9 : Rule (edge cde095661d1729f52) :=
  labelled_rule cde095661d1729f52 c2dff1cb8860a39ff c318e866e782d32cc ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @ce4f9e5172ad02082) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c0dcfd0c2c1c93182 : Universal (edge cd25919e99e469777) 15 :=
  combine_pieces cd25919e99e469777 cc836655ead792094 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @c8442477c59b9fb08) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c1ed238924baf3ebf : Universal (edge cae53a9ab4343d3a0) 13 :=
  LeafCertificates.relabel cae53a9ab4343d3a0 c2dff1cb8860a39ff ([0, 1, 2, 3, 4, 5, 6, 8, 9, 7]).get false (by decide) (by decide) (by exact @ce4f9e5172ad02082) (by decide)

def c97a5c9aeae6ed633 : Rule (edge c2a426a65056976c4) :=
  labelled_rule c2a426a65056976c4 c602132d6004cb7e8 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 5 (by exact @c162db06eab05943a) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cc70e9fb13e92bb7f : Rule (edge c2a426a65056976c4) :=
  labelled_rule c2a426a65056976c4 cd4f23b6cb43ac3c8 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inr (.inl 0), .inl 10, .inl 11, .inr (.inl 1)]).get
    18 2 (by exact @cb0dd22115f16bf25) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c698ef9c782e3b6d8 : Rule (edge cf678f34065282235) :=
  labelled_rule cf678f34065282235 c6a6e5c2f77faf316 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 5 (by exact @cc7958e23c4a936c2) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cd8dffd8dc435f885 : Rule (edge c2215c5544dec5b99) :=
  labelled_rule c2215c5544dec5b99 c6a6e5c2f77faf316 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 4 (by exact @cc7958e23c4a936c2) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c8c31d4b0e42a3e45 : Universal (edge c4970ec672f567328) 17 :=
  by_window ([cc3cb467ce794ea9f, c280ccf26ced28644, cf34d1c3caeb8852a] : List (Rule (edge c4970ec672f567328))).get 17 8 0 (by decide) (by decide)

def ccc3ac8617d497e70 : Rule (edge cf678f34065282235) :=
  labelled_rule cf678f34065282235 cf5c54c5ec6446504 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inl 9, .inl 10, .inr (.inl 1)]).get
    16 2 (by exact @c127f36bd32948ba9) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def c0503e42e8a9b10f4 : Rule (edge c2a426a65056976c4) :=
  labelled_rule c2a426a65056976c4 cf5c54c5ec6446504 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 9, .inl 10, .inr (.inl 2)]).get
    16 4 (by exact @c127f36bd32948ba9) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def cc3f79ed64b448636 : Rule (edge c4425b47496b47a1c) :=
  labelled_rule c4425b47496b47a1c cd4f23b6cb43ac3c8 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 10, .inl 11, .inr (.inl 2)]).get
    18 3 (by exact @cb0dd22115f16bf25) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c0a819b868c688dfa : Universal (edge cca983ecbd6c3b13b) 17 :=
  combine_pieces cca983ecbd6c3b13b c2af42835ebdaea6d c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @c1496ac83c108dd0f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ca7109a9bde3a6ecc : Universal (edge c0676744d245586fb) 15 :=
  combine_pieces c0676744d245586fb c86072e839257940e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @c8ef569c529d9afcf) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cfa2cbaa8147dfe7f : Universal (edge c3a445040357fef48) 18 :=
  LeafCertificates.relabel c3a445040357fef48 c0aa477a8ffb5a27e ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @cc8fc0f6dc59fc11f) (by decide)

theorem cf6ed848707e22f19 : Universal (edge c17e6b90df7116276) 15 :=
  by_window ([cab97ac5dc2cfcc13, c6aa370361e1e3e45, cfab0d82ba2a77946] : List (Rule (edge c17e6b90df7116276))).get 15 0 7 (by decide) (by decide)

def cb104424503558d4a : Rule (edge ca1e80512c196b767) :=
  labelled_rule ca1e80512c196b767 c462b5d0452a054ca c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c897e768630f504cb) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0c20cdb82f6c1775 : Universal (edge c5b75f3d84a4dda32) 14 :=
  by_window ([ca82924f4e268f5a8, c8ceb71c0b2c5c0e5, c32cecc1067f37005] : List (Rule (edge c5b75f3d84a4dda32))).get 14 0 6 (by decide) (by decide)

theorem cd9d7849cad1c070a : Universal (edge c6c3b824042f3e7ea) 15 :=
  by_window ([cafdfb85d650e8e4d, c85a5e992ba442c90] : List (Rule (edge c6c3b824042f3e7ea))).get 15 1 7 (by decide) (by decide)

def c0d99bcd8e3fffdc2 : Rule (edge cee6b8c61184a0da1) :=
  labelled_rule cee6b8c61184a0da1 cf57fbea96ae998c5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ce2759c8ca2c482fe) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9eca76ee117efd4a : Universal (edge c7a4e56d4e1a1aab0) 17 :=
  LeafCertificates.relabel c7a4e56d4e1a1aab0 c462b5d0452a054ca ([0, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11, 12, 13, 14, 5]).get false (by decide) (by decide) (by exact @c897e768630f504cb) (by decide)

theorem c4ac2024fb4a7922c : Universal (edge c99004f9348fd168a) 17 :=
  by_window ([c6c78a358c5793cab, c5ad9ffb9f383a612] : List (Rule (edge c99004f9348fd168a))).get 17 2 7 (by decide) (by decide)

def c5827a59e477c2350 : Rule (edge c18d5312e3de6c4a3) :=
  labelled_rule c18d5312e3de6c4a3 c5a5bdb3048657c04 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cff904f73001332e3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3db41443fba57e99 : Universal (edge c6cc13fe3367784de) 13 :=
  LeafCertificates.relabel c6cc13fe3367784de c585c15bac3680d99 ([0, 5, 6, 1, 2, 3, 4, 7, 8]).get false (by decide) (by decide) (by exact @cf754926077ac1ba8) (by decide)

def c92c46bc136ff1798 : Rule (edge c763d69b6f3ddaec2) :=
  labelled_rule c763d69b6f3ddaec2 c506505ea77394bb5 c62df69978d9a2812 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c12ec352a68cde960) (by decide) (by decide)

theorem c1796d2d6ef14c6e8 : Universal (edge c41c7d4b93892be70) 15 :=
  combine_pieces c41c7d4b93892be70 c37ceba3664224f8d c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9]).get
    15 2 (by exact @c65ee1087b403c39a) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem c181fe02e6ffce342 : Universal (edge cdde744e918143bc0) 15 :=
  by_window ([ce1dfef0eb3dd9374, c9e658be6969f93b5, c012b2d62fd3e198e] : List (Rule (edge cdde744e918143bc0))).get 15 0 7 (by decide) (by decide)

def c6fa66ff9308d467a : Rule (edge cc4fa8f2c15883cef) :=
  labelled_rule cc4fa8f2c15883cef c4781a4657d72e7b6 c053d872ca44ed434 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c120bc3aae040a387) (by decide) (by decide)

def c59fcc298fd564337 : Rule (edge c0efbe2632441446c) :=
  labelled_rule c0efbe2632441446c c318e866e782d32cc c053d872ca44ed434 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c120bc3aae040a387) (by decide) (by decide)

theorem cdeb4bd722d129dd6 : Universal (edge c7238a65db8b6ec9a) 21 :=
  LeafCertificates.relabel c7238a65db8b6ec9a c35741875202b3598 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c60b2a683e6ca44d2) (by decide)

theorem cd5bf776f45947394 : Universal (edge ca92b1d4a2158a6ea) 18 :=
  combine_pieces ca92b1d4a2158a6ea c7c32ddf77e61a2a8 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 3 (by exact @c04cecbc209e55ca4) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c050d02a0c1eb0e21 : Universal (edge cff12728bfa6cff1c) 20 :=
  ScoreSeed.by_scores ([c57fd9af4dbfd726b, cfbed371c3df852e4, c3fff0f2d543f1b01] : List (Rule (edge cff12728bfa6cff1c))).get 20 9 11 (by decide) c498d099da9fce307

theorem c3a46b4fb6271ddc5 : Universal (edge c4e08bafaf9d90904) 22 :=
  combine_pieces c4e08bafaf9d90904 c6ffa42808b5665d2 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @cf1c4737038e17f2d) (by exact @c23283b870e88006f) (by decide) (by decide)

def c9673d02be085f283 : Rule (edge cdb6889cc19284093) :=
  labelled_rule cdb6889cc19284093 c6b605b04c72dd83c c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @c488cb9dbded9c266) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c694941aa2550d69b : Rule (edge cf29c9f504ccaac2f) :=
  labelled_rule cf29c9f504ccaac2f c9ca27b31f24b380a c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 0 (by exact @ccdd33df0cebfe36d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c540c5c44889e88b3 : Rule (edge ce8f428be4f3b7194) :=
  labelled_rule ce8f428be4f3b7194 c6ab0918bcdc96009 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 0 (by exact @ca7ee83f672fef942) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd3f8421151635833 : Universal (edge c4c42c95bd336b39e) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4c42c95bd336b39e))).get ([c06a60c30d96743dd] : List (PortOrder.Rule (edge c4c42c95bd336b39e))).get 39 19 (by decide) (by decide) (by decide)

theorem cabf5cbd2a3104534 : Universal (edge c4bcf9a234612eba6) 18 :=
  ScoreSeed.by_scores ([c9199649279c4482c, cf72ffe3525ce2bf2, cec5a2573b6608891] : List (Rule (edge c4bcf9a234612eba6))).get 18 7 9 (by decide) c37f30430565d53bc

def ce1ffef1b5fc5b740 : Rule (edge c287ff8e3213c7e59) :=
  labelled_rule c287ff8e3213c7e59 c506505ea77394bb5 cb6cd6e6438bd34d6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c37ef4dce3c572600) (by decide) (by decide)

theorem ccaa3cbef4caebe0e : Universal (edge cbf2c6c41539dacad) 18 :=
  combine_pieces cbf2c6c41539dacad ce7947ca6cbb01957 c1750214bce3a5651 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 13 (by exact @c6e65cb480d534c6c) (by exact @ca9c63466669f3ead) (by decide) (by decide)

theorem c98aca92ac0aad828 : Universal (edge c228c78de7af7aa03) 20 :=
  ScoreSeed.by_scores ([cce124aa1b21be4e5, c4f1cc28210bc43ab, c1dc287c9853a1950] : List (Rule (edge c228c78de7af7aa03))).get 20 9 10 (by decide) cadf53e7acc4c9ee3

def cec1c74fcdb82a0d9 : Rule (edge c72866877618bd2cf) :=
  labelled_rule c72866877618bd2cf c506505ea77394bb5 c12ed55a4e064aeec ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cc72e45f407e21cd7) (by decide) (by decide)

def c7c80a7046e8f7851 : Rule (edge c39f70b4a387715e8) :=
  labelled_rule c39f70b4a387715e8 c506505ea77394bb5 cd2417d3b9acf285f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c93438afdc7766f08) (by decide) (by decide)

def c1a2dc36786b1762e : Rule (edge c0b58e5c660970919) :=
  labelled_rule c0b58e5c660970919 c1174e6d06029eaed c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @cf760047a71ee939b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd7466d35a059cafa : Universal (edge cd7f87eb00054d8fe) 15 :=
  combine_pieces cd7f87eb00054d8fe c354c4f2ed14040e5 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 3 (by exact @c159ea83ad366befd) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ce2075ae6c30e8bc3 : Universal (edge c94eff8b939f52fac) 22 :=
  by_window ([caed5170c96bb286b, cc46e706db4d7b6cc] : List (Rule (edge c94eff8b939f52fac))).get 22 11 0 (by decide) (by decide)

def c25eabf4451e9b933 : Rule (edge c39ee5c172d730ca5) :=
  labelled_rule c39ee5c172d730ca5 c96b3634a8c2c1ffb c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c3c79236cd45b85f2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1736eb15ab21538d : Rule (edge ccfcda9d011190c14) :=
  labelled_rule ccfcda9d011190c14 c35741875202b3598 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    21 6 (by exact @c60b2a683e6ca44d2) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem cfd1518f88f540cc3 : Universal (edge c1b0d97c207cec39d) 16 :=
  LeafCertificates.relabel c1b0d97c207cec39d c0dc47b0a51091b74 ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c0710bf02930b38fc) (by decide)

def cd7187f7915675ecc : Rule (edge c5668255544da07e8) :=
  labelled_rule c5668255544da07e8 c35741875202b3598 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    21 7 (by exact @c60b2a683e6ca44d2) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c40f0bc00c58c4b98 : Universal (edge cc86aa639de38c3e5) 17 :=
  by_window ([c6c9115a5ee7760d7, cb20fa196550a243e] : List (Rule (edge cc86aa639de38c3e5))).get 17 1 7 (by decide) (by decide)

theorem cf0e8b777ba43b6ca : Universal (edge c18463b402d3ecefa) 18 :=
  ScoreSeed.by_scores ([c478926a8a774cca2, c1792ecdfcf000415, c95d643e53e8b6bce] : List (Rule (edge c18463b402d3ecefa))).get 18 7 10 (by decide) c5f0a2fcc82899521

def cf239eff33cf39348 : Rule (edge cf483a75a5d848bdf) :=
  labelled_rule cf483a75a5d848bdf c506505ea77394bb5 ce0e4e39dbae26b27 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c4c76b14253ba6f2f) (by decide) (by decide)

def cf129c3fbd9226e06 : Rule (edge cdfb1e66d78be6697) :=
  labelled_rule cdfb1e66d78be6697 c506505ea77394bb5 c5690ff22cfa9dbb1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cbc2964931ee71c63) (by decide) (by decide)

def c76b7a3b395cea9c5 : Rule (edge cd613adc6254e9e3a) :=
  labelled_rule cd613adc6254e9e3a c506505ea77394bb5 c349687479f96334b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c336a03e8f04d6848) (by decide) (by decide)

def c6a7e21ac0c06d354 : Rule (edge cd613adc6254e9e3a) :=
  labelled_rule cd613adc6254e9e3a c9c4aad52b52a4ac3 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c6f881a6083e5c253) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4f59ab9782ffc4f9 : Rule (edge c9ce51edbc04a662a) :=
  labelled_rule c9ce51edbc04a662a c4781a4657d72e7b6 cb036e162b2442595 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @c8fb47e516a0d48ad) (by decide) (by decide)

theorem c6ff987ebf1ce9c92 : Universal (edge c8352684c304e1816) 22 :=
  by_window ([cb5da01496c53d4c1, c2dd1217a3782534a] : List (Rule (edge c8352684c304e1816))).get 22 11 0 (by decide) (by decide)

def c8e27eb5287026661 : Rule (edge c04eb610216c07ba6) :=
  labelled_rule c04eb610216c07ba6 c5321911615d10de5 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @ce11813c2e0c28167) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c529e4b12f3cba06c : Rule (edge c04eb610216c07ba6) :=
  labelled_rule c04eb610216c07ba6 c506505ea77394bb5 ce3193459411e03f1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c0cbbd5dc24239590) (by decide) (by decide)

theorem c92251d9b783451c4 : Universal (edge ced5d61173af1d22b) 21 :=
  combine_pieces ced5d61173af1d22b c35741875202b3598 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @c60b2a683e6ca44d2) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c8cc58de30c629429 : Rule (edge cbe2f84899dd416e9) :=
  labelled_rule cbe2f84899dd416e9 c4781a4657d72e7b6 cf5bd3783d500b29f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    1 21 (by exact @cd06fbaed28e3fe49) (by exact @c30a36d893841cefd) (by decide) (by decide)

theorem c68b824301f32868a : Universal (edge cdf4a25be2f68f75f) 16 :=
  LeafCertificates.relabel cdf4a25be2f68f75f ce9d2eb2def23d9da ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c2736b6cd93a797b1) (by decide)

theorem c48c0e9dc6be26cbe : Universal (edge c736ce08a7084cacc) 17 :=
  by_window ([ce6d4a9de8aa6ae67, ccdb84f6ec1b9048a] : List (Rule (edge c736ce08a7084cacc))).get 17 1 6 (by decide) (by decide)

def cc45b5839cc9c3275 : Rule (edge c21ad9d069112392c) :=
  labelled_rule c21ad9d069112392c c506505ea77394bb5 c62d185f69661d711 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cfb93148047cb7b43) (by decide) (by decide)

def c8d08ad4d2bb8e208 : Rule (edge c407fb4ae0a333c69) :=
  labelled_rule c407fb4ae0a333c69 c3105e97db1d4bdae c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @cb733f8b801acbe17) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfc3d1b121461c5e3 : Rule (edge c407fb4ae0a333c69) :=
  labelled_rule c407fb4ae0a333c69 c506505ea77394bb5 c8521adf6f89f9f11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ce373f5e4755f5202) (by decide) (by decide)

theorem ca82d81585f31f22a : Universal (edge c95b40a2f362adf65) 16 :=
  combine_pieces c95b40a2f362adf65 cb0f24c45b51d27c9 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @cc9f6a2d33bd3abb2) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c61f695e03340633b : Universal (edge c0f7e36d3d6993625) 16 :=
  combine_pieces c0f7e36d3d6993625 cb0f24c45b51d27c9 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @cc9f6a2d33bd3abb2) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c3f734f5502dafe53 : Rule (edge c26660f3368356356) :=
  labelled_rule c26660f3368356356 c506505ea77394bb5 c66c96db1527363ac ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c8f18560b65daa340) (by decide) (by decide)

theorem cf4f44e008418d15b : Universal (edge c18330694a563c25a) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c18330694a563c25a))).get ([c2ad1dabfdb9fb1e4] : List (PortOrder.Rule (edge c18330694a563c25a))).get 28 14 (by decide) (by decide) (by decide)

theorem cca812407e59bbabd : Universal (edge cc5426f82b5e0aa78) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc5426f82b5e0aa78))).get ([c7d843353d7dc4342] : List (PortOrder.Rule (edge cc5426f82b5e0aa78))).get 30 15 (by decide) (by decide) (by decide)

theorem c4f97e3275f802d55 : Universal (edge c289598879e416936) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c289598879e416936))).get ([cbb4810dde12f8cfe] : List (PortOrder.Rule (edge c289598879e416936))).get 32 16 (by decide) (by decide) (by decide)

theorem c657bb1c660b3f066 : Universal (edge c928d73c3ef2393da) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c928d73c3ef2393da))).get ([c51e5fd9103b49fc0] : List (PortOrder.Rule (edge c928d73c3ef2393da))).get 34 17 (by decide) (by decide) (by decide)

theorem cea01b4547445df76 : Universal (edge c614b8e2bc1baa4b9) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c614b8e2bc1baa4b9))).get ([c9636ee91231dcdf0] : List (PortOrder.Rule (edge c614b8e2bc1baa4b9))).get 36 18 (by decide) (by decide) (by decide)

theorem cd257c038521390d0 : Universal (edge ce57e7a6afc5e62fd) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce57e7a6afc5e62fd))).get ([c7977de3b854b9d01] : List (PortOrder.Rule (edge ce57e7a6afc5e62fd))).get 38 19 (by decide) (by decide) (by decide)

theorem c13b6354467174333 : Universal (edge ca181f628b0b1b1a6) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca181f628b0b1b1a6))).get ([ca5a1cc135e399b51] : List (PortOrder.Rule (edge ca181f628b0b1b1a6))).get 40 20 (by decide) (by decide) (by decide)

theorem c446b7112474be9c2 : Universal (edge c48b9a0927fc0e8dc) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c48b9a0927fc0e8dc))).get ([c6dea45291e5198b1] : List (PortOrder.Rule (edge c48b9a0927fc0e8dc))).get 42 21 (by decide) (by decide) (by decide)

def c8ab73143b7f24632 : Rule (edge cf77bd94d8c171395) :=
  labelled_rule cf77bd94d8c171395 cb5208d9aa9f460e2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cff855b33830feb50) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c28e925d27848b65d : Universal (edge cbde8403872358809) 16 :=
  LeafCertificates.relabel cbde8403872358809 c840680501d85e61d ([1, 0, 6, 7, 2, 3, 4, 5, 8, 9, 10]).get false (by decide) (by decide) (by exact @c1e4dd1594b48093f) (by decide)

theorem c82e429b9cf1a5483 : Universal (edge cadc444c732d5261f) 20 :=
  LeafCertificates.relabel cadc444c732d5261f c981b26b197caf4e9 ([6, 5, 7, 8, 0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @cd68caf805ac964d0) (by decide)

theorem c1e5a7323077fde33 : Universal (edge c6b93df5ababede08) 18 :=
  by_window ([cc1801271de3b569e, cda674f4f4eb5dc17] : List (Rule (edge c6b93df5ababede08))).get 18 7 0 (by decide) (by decide)

theorem cefa0d603748e5ec1 : Universal (edge c21ed2a7cd8e1181e) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c21ed2a7cd8e1181e))).get ([ca719e225f57835de, c9d1622caf763833c, ce3e606c0f2232666] : List (PortOrder.Rule (edge c21ed2a7cd8e1181e))).get 31 15 (by decide) (by decide) (by decide)

theorem ca0a6e75008cb4c70 : Universal (edge c90fb8f5aa228e814) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c90fb8f5aa228e814))).get ([c332981545ebd4e8b, c13d1c14496c049f2, ca93112e728e9c4e7] : List (PortOrder.Rule (edge c90fb8f5aa228e814))).get 33 16 (by decide) (by decide) (by decide)

theorem cb3568e6899297494 : Universal (edge cbaa605461733b3ac) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbaa605461733b3ac))).get ([cacb892b10ee20028, cd77516083c2acfdb, c3a6b79d49aacef4d] : List (PortOrder.Rule (edge cbaa605461733b3ac))).get 35 17 (by decide) (by decide) (by decide)

theorem cc1c6a11ee347f101 : Universal (edge cc8fd248387a0562b) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc8fd248387a0562b))).get ([cb535bcd933b76258, c8df30becb10435bc, c78481027fbf309aa] : List (PortOrder.Rule (edge cc8fd248387a0562b))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def cd21f82c2285d9630 : PortOrder.Rule (edge c7f5bf6fa52743785) :=
  PortOrder.labelled c7f5bf6fa52743785 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca5707fafa22e5df1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ca5707fafa22e5df1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6d89091bc536027e) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f5bf6fa52743785.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca5707fafa22e5df1 c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cec4296c8438843b7 : Universal (edge c16bbedc202a3c9ab) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c16bbedc202a3c9ab))).get ([c905d03599503ee90, c7f55b58c81053017, c8a5fe8a0ccae7ee3] : List (PortOrder.Rule (edge c16bbedc202a3c9ab))).get 33 16 (by decide) (by decide) (by decide)

theorem ce2a2a640804e90dd : Universal (edge c8df221a30ab03288) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8df221a30ab03288))).get ([c77505055092e5f92, c002b14901eb48bf7, c26eaa2290761c709] : List (PortOrder.Rule (edge c8df221a30ab03288))).get 35 17 (by decide) (by decide) (by decide)

theorem cff4883ee816ced75 : Universal (edge ccc9b8d5a062b0bb7) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccc9b8d5a062b0bb7))).get ([c4c205f23a5511bcf, cbd82559fa8e8378b, cac2bb2c8afaabafe] : List (PortOrder.Rule (edge ccc9b8d5a062b0bb7))).get 37 18 (by decide) (by decide) (by decide)

theorem c92b994e38d11127b : Universal (edge c2dbd38bb6a5f0dc9) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2dbd38bb6a5f0dc9))).get ([c611253001e04bac6, cd3136ff89677bcfa, c5830dc08fcd931d9] : List (PortOrder.Rule (edge c2dbd38bb6a5f0dc9))).get 35 17 (by decide) (by decide) (by decide)

theorem c5fa8b34c03f414ac : Universal (edge c1c32158764ea5f5e) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1c32158764ea5f5e))).get ([c3171c674111a4d87] : List (PortOrder.Rule (edge c1c32158764ea5f5e))).get 28 14 (by decide) (by decide) (by decide)

theorem c0783d16bbf0709f5 : Universal (edge c51717bb36ddf05e1) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c51717bb36ddf05e1))).get ([c547177bf992aae35] : List (PortOrder.Rule (edge c51717bb36ddf05e1))).get 30 15 (by decide) (by decide) (by decide)

theorem c3977ed7b8e95817c : Universal (edge c1546dd49f6bc555c) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1546dd49f6bc555c))).get ([c31de6bd58de675e8] : List (PortOrder.Rule (edge c1546dd49f6bc555c))).get 32 16 (by decide) (by decide) (by decide)

theorem c07b323e879bb406e : Universal (edge c1b516ace5ff1a98a) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1b516ace5ff1a98a))).get ([cfe41e99951e3b901] : List (PortOrder.Rule (edge c1b516ace5ff1a98a))).get 34 17 (by decide) (by decide) (by decide)

theorem cbfebf7fe267066c8 : Universal (edge cd80e3e90cb16438d) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd80e3e90cb16438d))).get ([c77a01dd29512b615] : List (PortOrder.Rule (edge cd80e3e90cb16438d))).get 36 18 (by decide) (by decide) (by decide)

theorem cd99b52faa7c5f485 : Universal (edge c87b668504544bb15) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c87b668504544bb15))).get ([c48f702c27a09d006] : List (PortOrder.Rule (edge c87b668504544bb15))).get 38 19 (by decide) (by decide) (by decide)

theorem cfd4c70b9e07e8f0d : Universal (edge c2bfbaa81099bbba7) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2bfbaa81099bbba7))).get ([c3f2a60427da1795c] : List (PortOrder.Rule (edge c2bfbaa81099bbba7))).get 40 20 (by decide) (by decide) (by decide)

theorem cf083e172dd030ca2 : Universal (edge ce7a70915d66158d2) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce7a70915d66158d2))).get ([c209ff7b4e402276c] : List (PortOrder.Rule (edge ce7a70915d66158d2))).get 42 21 (by decide) (by decide) (by decide)

theorem c1578d1a07278977e : Universal (edge c826edf03fbecae4f) 18 :=
  LeafCertificates.relabel c826edf03fbecae4f c614f91938b18e7b8 ([0, 12, 13, 14, 6, 5, 7, 8, 10, 9, 11, 1, 2, 3, 4, 15, 16]).get false (by decide) (by decide) (by exact @c6eb8fc974df0da7c) (by decide)

def c949964bb659feea4 : Rule (edge c52df0cc243f9c8e9) :=
  labelled_rule c52df0cc243f9c8e9 c506505ea77394bb5 c4285982d2bbb6463 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @ceaa84fcdfe09ac46) (by decide) (by decide)

theorem cc48ab5286c5d1474 : Universal (edge cbc950584e4a82fb3) 19 :=
  LeafCertificates.relabel cbc950584e4a82fb3 cb46239f4b72304b2 ([0, 12, 13, 14, 6, 5, 7, 8, 10, 9, 11, 1, 2, 3, 4, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8ae5dc1164a43b04) (by decide)

def c2a3a29c25ddb2687 : Rule (edge cf62390cb1ae247fb) :=
  labelled_rule cf62390cb1ae247fb c506505ea77394bb5 c3b58bcee1c1d2846 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c5cde6f92a853507c) (by decide) (by decide)

theorem c58baef865dce272e : Universal (edge c5ac886648d4eef9c) 20 :=
  LeafCertificates.relabel c5ac886648d4eef9c ce4065bc6f629fa01 ([0, 12, 13, 14, 6, 5, 7, 8, 10, 9, 11, 1, 2, 3, 4, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @cea97f5a39edba53c) (by decide)

theorem c8dcc49e1d01c66fd : Universal (edge cd87bd5ec55487cf9) 18 :=
  by_window ([cd8f7b672eb1b619d, c36aeebc2c5fce6d8] : List (Rule (edge cd87bd5ec55487cf9))).get 18 7 0 (by decide) (by decide)

theorem c7b8eb50f9f5c511c : Universal (edge c545d3645d0017032) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c545d3645d0017032))).get ([cefa4e9b20c5bcde9, c35fceef3088b3b75, cbf18e859e54dd8b5] : List (PortOrder.Rule (edge c545d3645d0017032))).get 31 15 (by decide) (by decide) (by decide)

theorem c4c677f954ed972fb : Universal (edge cf63ee0c72fe5ac73) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf63ee0c72fe5ac73))).get ([cdbc1e2b22f549bde, c56b07c146ed4bb64, c8c4951373a5b3a00] : List (PortOrder.Rule (edge cf63ee0c72fe5ac73))).get 33 16 (by decide) (by decide) (by decide)

theorem c31dd07f96a35ae6d : Universal (edge ca985c5da41f0b5e8) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca985c5da41f0b5e8))).get ([cdb6fdfef712e9788, ced0e7b0f75ee055d, cecd23acd962461c8] : List (PortOrder.Rule (edge ca985c5da41f0b5e8))).get 35 17 (by decide) (by decide) (by decide)

theorem c8377bdf7ae182445 : Universal (edge cae56f959db318eae) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cae56f959db318eae))).get ([ce2c1b60e366e9c11, c4e9e3b61645173b5, c260af80f9c7ec426] : List (PortOrder.Rule (edge cae56f959db318eae))).get 37 18 (by decide) (by decide) (by decide)

theorem c178a7f2f4ebfba40 : Universal (edge c6e2ea9455862aba9) 17 :=
  LeafCertificates.relabel c6e2ea9455862aba9 c6d657c8a5814c89c ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c50fe47f7253681bc) (by decide)

theorem c920d40178d69a980 : Universal (edge c13922181decc16e0) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c13922181decc16e0))).get ([c8cc3fda238a36ccd, cab7d2f3cab4b9f08, c832bcb72e3523541] : List (PortOrder.Rule (edge c13922181decc16e0))).get 33 16 (by decide) (by decide) (by decide)

theorem c3838c8ffad3a25f0 : Universal (edge cd2fef2c2250c2c89) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd2fef2c2250c2c89))).get ([c57999b83f55b1e62, c48f7036bc6608fd5, cbc1d52435a7877d5] : List (PortOrder.Rule (edge cd2fef2c2250c2c89))).get 35 17 (by decide) (by decide) (by decide)

theorem c3b8a7cbc57e6466b : Universal (edge cf27b496d20a727d7) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf27b496d20a727d7))).get ([c643cd12e0aca6589, cf44fcbb9d60b1ea2, ca40135602d5f69b9] : List (PortOrder.Rule (edge cf27b496d20a727d7))).get 37 18 (by decide) (by decide) (by decide)

theorem c634de5de775fbad8 : Universal (edge ca040f0a212d1217f) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca040f0a212d1217f))).get ([ca750ef90b7ae7205, cb88903acc8b66c4b, cc62211363b33073b] : List (PortOrder.Rule (edge ca040f0a212d1217f))).get 35 17 (by decide) (by decide) (by decide)

theorem ce18176186419bac3 : Universal (edge c32e0fee33a02f8ee) 24 := by
  intro V _ R law room; exact single c79231e9aec47c213 R law (by change 24≤_; omega)

theorem c00df733dcd45bc52 : Universal (edge c97efc41742438203) 26 := by
  intro V _ R law room; exact single c6a885cf75dca99e6 R law (by change 26≤_; omega)

theorem c62ee87414c4e5463 : Universal (edge c6918018517ca15de) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6918018517ca15de))).get ([c70da19f03a1215be] : List (PortOrder.Rule (edge c6918018517ca15de))).get 28 14 (by decide) (by decide) (by decide)

theorem c3af832cd10adf813 : Universal (edge cfadbe47b31d30154) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfadbe47b31d30154))).get ([cdc0fb7f9829177dc] : List (PortOrder.Rule (edge cfadbe47b31d30154))).get 30 15 (by decide) (by decide) (by decide)

theorem c01e288ff20690d06 : Universal (edge cdfe9179b12f3b573) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdfe9179b12f3b573))).get ([cf0ec0d85cb928e22] : List (PortOrder.Rule (edge cdfe9179b12f3b573))).get 32 16 (by decide) (by decide) (by decide)

theorem c0bea83cc88ee0aa5 : Universal (edge c5392665fb056a6e7) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5392665fb056a6e7))).get ([cbcb66b36de8aed4b] : List (PortOrder.Rule (edge c5392665fb056a6e7))).get 34 17 (by decide) (by decide) (by decide)

theorem c4e8c88108f970bfc : Universal (edge c594e6105b46e84b9) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c594e6105b46e84b9))).get ([cfe70b963ac1e14cc] : List (PortOrder.Rule (edge c594e6105b46e84b9))).get 36 18 (by decide) (by decide) (by decide)

theorem ccbe4ae458fbfb70f : Universal (edge c228482bf61eaf1ce) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c228482bf61eaf1ce))).get ([c6e7719a0d2a7358e] : List (PortOrder.Rule (edge c228482bf61eaf1ce))).get 38 19 (by decide) (by decide) (by decide)

theorem cff70003a1c18ac86 : Universal (edge c1fecd786fb451a2c) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1fecd786fb451a2c))).get ([c2226584526bb5537] : List (PortOrder.Rule (edge c1fecd786fb451a2c))).get 40 20 (by decide) (by decide) (by decide)

theorem c389a860bef752f20 : Universal (edge cc3226f25b07597b6) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc3226f25b07597b6))).get ([cb2c2e80ccb5f4428] : List (PortOrder.Rule (edge cc3226f25b07597b6))).get 42 21 (by decide) (by decide) (by decide)

def c08609bff915a0e4b : Rule (edge cdeecfdf696e40ff3) :=
  labelled_rule cdeecfdf696e40ff3 c862c80419a7200aa c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c5d9c70f270927f4f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1950a9c056437352 : Rule (edge cb9c76107cb1cc822) :=
  labelled_rule cb9c76107cb1cc822 c6908af8c87dfe9b6 c6e1d40dd8538b2d3 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @cad6b16d14ebaaee9) (by exact @c5c8d87e1077131ab) (by decide) (by decide)

def ca208bca04c895190 : Rule (edge cb9c76107cb1cc822) :=
  labelled_rule cb9c76107cb1cc822 c506505ea77394bb5 c6b8612d6bbbb2348 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c49ac340a88d5b2c5) (by decide) (by decide)

def c5872375ce4d0b564 : Rule (edge cdabdce6ea0ac655a) :=
  labelled_rule cdabdce6ea0ac655a c3f581db832506b50 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cfc49e0c1c9e128ba) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc89857dc324dc46e : Rule (edge c9c3185f2b7dd8916) :=
  labelled_rule c9c3185f2b7dd8916 c6b9e3bf468a9f360 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c4cb24bce4e40e157) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c897bc161e69eac5b : Rule (edge c9b6be4249e867711) :=
  labelled_rule c9b6be4249e867711 c506505ea77394bb5 c58f3a9c9ed6604a9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c9fbb7d54904a8fc2) (by decide) (by decide)

def cbd585d8924dea44a : Rule (edge cef0a136dec4a69e5) :=
  labelled_rule cef0a136dec4a69e5 c41d6648bd554aee2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @ce4ce3e3141211a4b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdbf1cd2dd749e01c : Rule (edge cc049fe2f0eabb6d4) :=
  labelled_rule cc049fe2f0eabb6d4 c506505ea77394bb5 c9729e4c057eae93a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c62e4c0ba0c3643c8) (by decide) (by decide)

def cf5d341efdceac593 : Rule (edge c50f64decd16b9c48) :=
  labelled_rule c50f64decd16b9c48 cc5db0d8611b870fe c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cca6e3bd091439536) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5e3fc3792b36a4f1 : Universal (edge c2a294b09280f5d0a) 21 :=
  by_window ([c46534e4a761477a1, c53d69582754ae28a] : List (Rule (edge c2a294b09280f5d0a))).get 21 7 0 (by decide) (by decide)

theorem c2677064ad25638dc : Universal (edge ccd8bebc3d89058ac) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccd8bebc3d89058ac))).get ([c4f0f9f0ef1e50bf6] : List (PortOrder.Rule (edge ccd8bebc3d89058ac))).get 40 20 (by decide) (by decide) (by decide)

theorem cbe0c721720c4a1db : Universal (edge c92348b0efedf5c87) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c92348b0efedf5c87))).get ([c2359da2164b044b1, c021e9176be13169e, ce7aeecec44d1d63d] : List (PortOrder.Rule (edge c92348b0efedf5c87))).get 31 15 (by decide) (by decide) (by decide)

theorem ccf4479625449823a : Universal (edge c4b4abd29194c3174) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4b4abd29194c3174))).get ([c52bc504ee68b8b9f, c7e712d3e355a7e55, c3af89ece1e9e053e] : List (PortOrder.Rule (edge c4b4abd29194c3174))).get 33 16 (by decide) (by decide) (by decide)

theorem ccdb6510d0eba9d52 : Universal (edge cccfc17407724e8b6) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cccfc17407724e8b6))).get ([c248da1084ba21e1a, c75f1f08459b2343f, cc960d53151e3b138] : List (PortOrder.Rule (edge cccfc17407724e8b6))).get 35 17 (by decide) (by decide) (by decide)

theorem ca5a0cfaff9ab851d : Universal (edge c60fd1c32c4282dff) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c60fd1c32c4282dff))).get ([cd3b107171df82cf9, c4ce5431f05a7c5e3, c6695c7a476c3471d] : List (PortOrder.Rule (edge c60fd1c32c4282dff))).get 37 18 (by decide) (by decide) (by decide)

theorem cdcf455c7162b8984 : Universal (edge c7e9f5c5baa3afc8f) 17 :=
  LeafCertificates.relabel c7e9f5c5baa3afc8f c05bd72c1bf1d04c5 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c7eca8a73d3276610) (by decide)

theorem c479c6f277a333de8 : Universal (edge c1af476070071bc17) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1af476070071bc17))).get ([cffd6ee30ae024b5b, cbb4a165d4ddcad70, cdedeac59a679aae1] : List (PortOrder.Rule (edge c1af476070071bc17))).get 33 16 (by decide) (by decide) (by decide)

theorem c82bd00f4c7941655 : Universal (edge c535add9fe7e38059) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c535add9fe7e38059))).get ([c7ae0980cc9aa47b0, c915dab05e63fd1e9, c7695592fb5057ebd] : List (PortOrder.Rule (edge c535add9fe7e38059))).get 35 17 (by decide) (by decide) (by decide)

theorem c71be8d6724b5bc86 : Universal (edge c5a1d68262522fd0d) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5a1d68262522fd0d))).get ([cc98d0a0b336a5df9, ce561eb225f76a70c, c9af9dd79bd2399cf] : List (PortOrder.Rule (edge c5a1d68262522fd0d))).get 37 18 (by decide) (by decide) (by decide)

theorem c4ac68846e68bdde1 : Universal (edge c02b06194da1742e3) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c02b06194da1742e3))).get ([c9bc9bca8c309b949, ce35ecbf8988da7a9, c772532c13753a6aa] : List (PortOrder.Rule (edge c02b06194da1742e3))).get 35 17 (by decide) (by decide) (by decide)

theorem cc6595d8de18fa23c : Universal (edge c070f0e96e50af418) 12 :=
  combine_pieces c070f0e96e50af418 c394433831b5035d4 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @c3a2bd80c20d40ca5) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem cf6a4a809c1684f6f : Universal (edge c83a733ab5ac60018) 24 := by
  intro V _ R law room; exact single c63e9a18d705b668c R law (by change 24≤_; omega)

theorem cf78aa4de56f8bad5 : Universal (edge cf9a7d0ea5ec97747) 26 := by
  intro V _ R law room; exact single c3793ff1662601de4 R law (by change 26≤_; omega)

theorem c21bf51e64af88ecb : Universal (edge c477bb32f9abfdfda) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c477bb32f9abfdfda))).get ([c6ff286e41b7648bc] : List (PortOrder.Rule (edge c477bb32f9abfdfda))).get 28 14 (by decide) (by decide) (by decide)

theorem c0340e35d56ebbfcb : Universal (edge c51efa62bcd808aa5) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c51efa62bcd808aa5))).get ([ca4a4d1de9f36df54] : List (PortOrder.Rule (edge c51efa62bcd808aa5))).get 30 15 (by decide) (by decide) (by decide)

theorem cf88481f596c12ea2 : Universal (edge c0f431be9f360a8de) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0f431be9f360a8de))).get ([c73052c47939d8e99] : List (PortOrder.Rule (edge c0f431be9f360a8de))).get 32 16 (by decide) (by decide) (by decide)

theorem cb81854383888b268 : Universal (edge c0b744f6ae99aff87) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0b744f6ae99aff87))).get ([ccb1ef588fbe0b77e] : List (PortOrder.Rule (edge c0b744f6ae99aff87))).get 34 17 (by decide) (by decide) (by decide)

theorem c7400e2380f64f65b : Universal (edge cd3c459e871ab3ae3) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd3c459e871ab3ae3))).get ([c607e40960dfb65f0] : List (PortOrder.Rule (edge cd3c459e871ab3ae3))).get 36 18 (by decide) (by decide) (by decide)

theorem c4328a4b98ad5b2eb : Universal (edge cf59a4721eea35e42) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf59a4721eea35e42))).get ([cbb5673ac3564210e] : List (PortOrder.Rule (edge cf59a4721eea35e42))).get 38 19 (by decide) (by decide) (by decide)

theorem c0009cdb54f6e00db : Universal (edge ce95451f98a2b9942) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce95451f98a2b9942))).get ([cab51b6af82611e8f] : List (PortOrder.Rule (edge ce95451f98a2b9942))).get 40 20 (by decide) (by decide) (by decide)

theorem c982161c02604d490 : Universal (edge c0f1bcbdf7095bb3f) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0f1bcbdf7095bb3f))).get ([c11953f9ea9c350ee] : List (PortOrder.Rule (edge c0f1bcbdf7095bb3f))).get 42 21 (by decide) (by decide) (by decide)

theorem c49d32493c18a8fab : Universal (edge ce726becec4bbe5ec) 16 :=
  LeafCertificates.relabel ce726becec4bbe5ec cb2226a29fd814fff ([2, 1, 3, 4, 0, 12, 13, 14, 10, 9, 11, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @cf260b803aae72223) (by decide)

def c3db0e12e155d8028 : Rule (edge c4ada01250e64a010) :=
  labelled_rule c4ada01250e64a010 c506505ea77394bb5 cca9baa984aca59b0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cbeb6ac195c2a8bec) (by decide) (by decide)

theorem c0d90d09e9c6f516b : Universal (edge c83c7596e3c21cbcd) 17 :=
  LeafCertificates.relabel c83c7596e3c21cbcd c2d0468e1ee0af5cf ([6, 5, 7, 8, 0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 15]).get false (by decide) (by decide) (by exact @ca94efde2bd14b8cd) (by decide)

theorem cade92b2a637323b3 : Universal (edge c505d8983b6d8b4f7) 14 :=
  by_window ([c7a23e9b71b81bd1b, cc2e642c5d14cd088] : List (Rule (edge c505d8983b6d8b4f7))).get 14 2 5 (by decide) (by decide)

def c005c907ccf991ca7 : Rule (edge c8236fc4cd02ae94a) :=
  labelled_rule c8236fc4cd02ae94a c4038fb9b25c265fd c394433831b5035d4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c3a2bd80c20d40ca5) (by decide) (by decide)

theorem ce962ee8f7b037304 : Universal (edge cf54d3cefe1de9488) 18 :=
  LeafCertificates.relabel cf54d3cefe1de9488 c451f84c58a25ed1e ([6, 5, 7, 8, 0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 15, 16]).get false (by decide) (by decide) (by exact @cce5595a354655db6) (by decide)

theorem c970f36d4b028b501 : Universal (edge cdc4aec6db22ace59) 15 :=
  combine_pieces cdc4aec6db22ace59 ccb5f53556ab892c4 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @cb1f2ff231e6fe20a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c9fe44517c20ee37d : Rule (edge c429b53aacb435f1f) :=
  labelled_rule c429b53aacb435f1f c23c160a343dda29e c394433831b5035d4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c3a2bd80c20d40ca5) (by decide) (by decide)

theorem c08379ac5316b148b : Universal (edge cd68a80f4b5c55700) 19 :=
  LeafCertificates.relabel cd68a80f4b5c55700 ccc19e248fea836b0 ([6, 5, 7, 8, 0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8ef58886dd58f2ce) (by decide)

theorem cc6080debb857e957 : Universal (edge cdb3917c8a54070e4) 17 :=
  combine_pieces cdb3917c8a54070e4 cc8ae086107014b1b c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @cb5f9bff65aff33bc) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cf7e95f4d511fc612 : Rule (edge c725557365fc08635) :=
  labelled_rule c725557365fc08635 c610b7f39ce6e06a1 c394433831b5035d4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @c3a2bd80c20d40ca5) (by decide) (by decide)

def c319103a11e0cefeb : Rule (edge c7db409b5a3820516) :=
  labelled_rule c7db409b5a3820516 c39315d2811f7a033 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c075cdf4b0f03a9e1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2e4b23be24174a01 : Rule (edge ccbd46e6f04f1f00e) :=
  labelled_rule ccbd46e6f04f1f00e c8fc51f7eb37c7936 c394433831b5035d4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 11 (by exact @c9a42a21c55c730d0) (by exact @c3a2bd80c20d40ca5) (by decide) (by decide)

theorem c92e6b155b5dcf958 : Universal (edge c99016e2eef8e11e4) 19 :=
  combine_pieces c99016e2eef8e11e4 cfabf28dfd73f17ab c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 2 (by exact @c75dcfb860469c3c9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

noncomputable def ccf65fbcbd4cfd043 : PortOrder.Rule (edge cc091b0f0f4f4b4af) :=
  PortOrder.labelled cc091b0f0f4f4b4af (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ced01a567011fdf34 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ced01a567011fdf34 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5a5f8c13bd52bd7b) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc091b0f0f4f4b4af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ced01a567011fdf34 c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c48dd886bb2fe9560 : Universal (edge cad1cd24c4eaf19d3) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cad1cd24c4eaf19d3))).get ([c337fabe546576966, cae9c4c35d60d09af, cd289a24da7ba5d5f] : List (PortOrder.Rule (edge cad1cd24c4eaf19d3))).get 31 15 (by decide) (by decide) (by decide)

theorem c0f7ca3dd5a2bba9c : Universal (edge cff5b110e03b4307d) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cff5b110e03b4307d))).get ([c5cf189e5216264f2, cb669e755df5c35bf, c2a62ef4771cb959a] : List (PortOrder.Rule (edge cff5b110e03b4307d))).get 33 16 (by decide) (by decide) (by decide)

theorem c839d8dc9dabcb4ab : Universal (edge c06316959e3183c12) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c06316959e3183c12))).get ([ccc6c8690541acf36, ce7f703ce05efc015, cd46aa19be1328ad5] : List (PortOrder.Rule (edge c06316959e3183c12))).get 35 17 (by decide) (by decide) (by decide)

theorem cd8d94fadb0b97e88 : Universal (edge ca797f91f5dde8873) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca797f91f5dde8873))).get ([ca79e93f10e697561, cc5f9c2db88cc7087, c77361e6534293121] : List (PortOrder.Rule (edge ca797f91f5dde8873))).get 37 18 (by decide) (by decide) (by decide)

theorem caee72bb9e12aa121 : Universal (edge c0fbfa6560d370da3) 17 :=
  LeafCertificates.relabel c0fbfa6560d370da3 ced58d5cad9915b76 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c9787fc7b93e6a0b6) (by decide)

theorem cdcfacb804688e9e5 : Universal (edge c3dd1efff5fad3f70) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3dd1efff5fad3f70))).get ([c4aeeb285c581d8cc, cdcfc9d0dbd35fabb, cdf6feffad24ab46c] : List (PortOrder.Rule (edge c3dd1efff5fad3f70))).get 33 16 (by decide) (by decide) (by decide)

theorem c96389bf43409f155 : Universal (edge c078f738f6419887d) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c078f738f6419887d))).get ([ca31261a8dfe315ac, c8a168b710de7844e, cf3b4cd10fb3ad4a1] : List (PortOrder.Rule (edge c078f738f6419887d))).get 35 17 (by decide) (by decide) (by decide)

theorem c93ed39c36f139603 : Universal (edge c413183df2eea36e7) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c413183df2eea36e7))).get ([cb37e533095488b42, c7c4e78c9abd64969, c03419b225170090c] : List (PortOrder.Rule (edge c413183df2eea36e7))).get 37 18 (by decide) (by decide) (by decide)

theorem c4f567efeb6d5c54f : Universal (edge c6157d365fe93c040) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6157d365fe93c040))).get ([cc385266ad15bd6e6, c89c1f80eed8adb8f, cfd0bb0f0d6ff6a96] : List (PortOrder.Rule (edge c6157d365fe93c040))).get 35 17 (by decide) (by decide) (by decide)

theorem c8c7a6d2f4121e55c : Universal (edge cc6f16364fd6d9a2e) 14 :=
  combine_pieces cc6f16364fd6d9a2e cdb3800160aabe5bc cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @c15fd495bc1eab79a) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c4895046238683ac7 : Universal (edge c780821467a23ba85) 24 := by
  intro V _ R law room; exact single ce3131cb8bd372fac R law (by change 24≤_; omega)

theorem cb8c21770f39f88ec : Universal (edge c26b191bd8c4535d9) 26 := by
  intro V _ R law room; exact single ceaefd9166915c2ca R law (by change 26≤_; omega)

theorem c6db26fd063989667 : Universal (edge c54df25469ef83610) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c54df25469ef83610))).get ([c000bc2a98ce14a99] : List (PortOrder.Rule (edge c54df25469ef83610))).get 28 14 (by decide) (by decide) (by decide)

theorem cf20e76afe86fc944 : Universal (edge c597e657dea76ce78) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c597e657dea76ce78))).get ([cf1b0af8ba7bc3560] : List (PortOrder.Rule (edge c597e657dea76ce78))).get 30 15 (by decide) (by decide) (by decide)

theorem c971609fbc15d17f3 : Universal (edge ce14d154347264dba) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce14d154347264dba))).get ([ce97f212ecca22acf] : List (PortOrder.Rule (edge ce14d154347264dba))).get 32 16 (by decide) (by decide) (by decide)

theorem cb59674c2e0cade4b : Universal (edge c906f874c34468876) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c906f874c34468876))).get ([c540c1d3bc3c4be7b] : List (PortOrder.Rule (edge c906f874c34468876))).get 34 17 (by decide) (by decide) (by decide)

theorem c6ac752ee4a278abc : Universal (edge c0691ba392f0f52ee) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0691ba392f0f52ee))).get ([c52bc2d72ca51e634] : List (PortOrder.Rule (edge c0691ba392f0f52ee))).get 36 18 (by decide) (by decide) (by decide)

theorem c562c61962573bbe9 : Universal (edge c8d40f128c2634b5f) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8d40f128c2634b5f))).get ([ca32e211b483cacf2] : List (PortOrder.Rule (edge c8d40f128c2634b5f))).get 38 19 (by decide) (by decide) (by decide)

theorem c7cb3f5bccc954140 : Universal (edge c386dd3f2117760cf) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c386dd3f2117760cf))).get ([c1389a9badcfe7a5a] : List (PortOrder.Rule (edge c386dd3f2117760cf))).get 40 20 (by decide) (by decide) (by decide)

theorem cccccd5054d03d1cc : Universal (edge c47871a5155fa272c) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c47871a5155fa272c))).get ([c806cf4f47a2a0333] : List (PortOrder.Rule (edge c47871a5155fa272c))).get 42 21 (by decide) (by decide) (by decide)

theorem c57547b2f3aaf0a47 : Universal (edge c8f734249acbbb1cd) 16 :=
  LeafCertificates.relabel c8f734249acbbb1cd cb2226a29fd814fff ([2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 0, 13, 14]).get true (by decide) (by decide) (by exact @cf260b803aae72223) (by decide)

theorem c5fd129329e561cc5 : Universal (edge cac88afc127ecfbf2) 16 :=
  combine_pieces cac88afc127ecfbf2 cca4e684fb4e28d90 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @c718097052ba112bc) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc3d0f5ce2f5df18f : Rule (edge c270780d021801b4c) :=
  labelled_rule c270780d021801b4c c3e6adb91081cfa3f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c2c1968db13bb61f8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd4ae2465ba7d756f : Universal (edge ce8d1839195ca9126) 16 :=
  combine_pieces ce8d1839195ca9126 c96ff58407d940e54 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @c95575be807e7e5af) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c4321f5fb6943a43c : Rule (edge c26fc6609f920e14c) :=
  labelled_rule c26fc6609f920e14c c571949966d6ddecf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c69a913024e673bc6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd164b42642f16516 : Rule (edge c1f1934c017ea34be) :=
  labelled_rule c1f1934c017ea34be c506505ea77394bb5 c985b4eabf68db611 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cf56da84af0a70ee0) (by decide) (by decide)

def c3f19f8ebe18c8b11 : Rule (edge cf34d7725e5886f19) :=
  labelled_rule cf34d7725e5886f19 c23c160a343dda29e c8184663535f1e7f7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 16 (by exact @c3eac7d81e22cfc6b) (by exact @c172820bc2a483840) (by decide) (by decide)

def c17087bdab38ec74c : Rule (edge cea88879ad23093c2) :=
  labelled_rule cea88879ad23093c2 c995229251a99b87d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @ce3e2bb70971bc168) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c91086f3a0799816e : Rule (edge c63549862b04a84e7) :=
  labelled_rule c63549862b04a84e7 c506505ea77394bb5 ca175c3344e1eda52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c646d0dee6b0c24ef) (by decide) (by decide)

def ca1b86ab1d9e2dfb8 : Rule (edge c63549862b04a84e7) :=
  labelled_rule c63549862b04a84e7 c610b7f39ce6e06a1 c8184663535f1e7f7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 16 (by exact @c3ce7e2d578d5b7e1) (by exact @c172820bc2a483840) (by decide) (by decide)

theorem s58r4t0 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 4 0) 38 :=
  SingleCatalog.placed _ c694bc314cf78b413 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9b2685d2e797ce6c) (by decide)

theorem ce0121d1943d436e4 : Universal (edge cd4b962b6f06595e2) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd4b962b6f06595e2))).get ([c25b1a8a163e7f5a1] : List (PortOrder.Rule (edge cd4b962b6f06595e2))).get 40 20 (by decide) (by decide) (by decide)

def c050f497c0e886e3d : Rule (edge c1b6daf31778a29db) :=
  labelled_rule c1b6daf31778a29db cc446cb02c3f9e5e3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c247cf2dd1ce870df) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cca223a3c6e64840b : Universal (edge c1308f99da52c36a1) 16 :=
  combine_pieces c1308f99da52c36a1 c3e141f9a48806c9f cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @c0a1cc63bd1360ae5) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c5aed9ba3dca87752 : Rule (edge cf51f025251fadd03) :=
  labelled_rule cf51f025251fadd03 c6908af8c87dfe9b6 c8eb2d2350ab95e5e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @c0a69e41c66a4b563) (by decide) (by decide)

theorem c47d418e2f78a8ad2 : Universal (edge cb1309582d1172f0f) 14 :=
  combine_pieces cb1309582d1172f0f c8eb2d2350ab95e5e c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @c0a69e41c66a4b563) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c79d12b94fb4ccdf3 : Rule (edge c871c9fca79897ed9) :=
  labelled_rule c871c9fca79897ed9 c2356149a814602a0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c1b7354a028abd7a6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c53cb66b4018811b4 : Universal (edge c03cb3213088f303f) 17 :=
  combine_pieces c03cb3213088f303f c27e04915d62d7b6f cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @c0a79472a0d328647) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c0191e92bfec57e3a : Rule (edge c095b3da1ddd2ed90) :=
  labelled_rule c095b3da1ddd2ed90 c6908af8c87dfe9b6 c55fb23a568796ae8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @cea485f193eadca7c) (by decide) (by decide)

theorem cffa7ca22032ce3de : Universal (edge c0c1afed5bdb45456) 16 :=
  combine_pieces c0c1afed5bdb45456 c55fb23a568796ae8 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @cea485f193eadca7c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c64ce028aac840df8 : Rule (edge c8f2c62a25e79ddc4) :=
  labelled_rule c8f2c62a25e79ddc4 c197c0b23bf7dac68 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c1af389c09d8cc916) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2e84b8b4c15ec094 : Universal (edge cd6f178b0e40f5373) 18 :=
  LeafCertificates.relabel cd6f178b0e40f5373 c0b117ba11e5a5df7 ([1, 0, 9, 10, 11, 2, 4, 5, 6, 3, 7, 8]).get false (by decide) (by decide) (by exact @c5540cd6859ea694b) (by decide)

theorem c4683afd14ecf223c : Universal (edge cb0f061ef26490b32) 16 :=
  by_window ([cf1fa0c860060d0f4, ca25bce24e9f2714a] : List (Rule (edge cb0f061ef26490b32))).get 16 5 0 (by decide) (by decide)

theorem cba6c815c4ac4f098 : Universal (edge c39ce3384a389a67b) 19 :=
  combine_pieces c39ce3384a389a67b c285d10e66bf573d0 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 2 (by exact @c2f0f400c41c1656e) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem ccfa0047cee7ba7d5 : Universal (edge ce7f8b9317568b35a) 16 :=
  combine_pieces ce7f8b9317568b35a c8184663535f1e7f7 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    16 1 (by exact @c172820bc2a483840) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem s58r3t1 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 3 1) 38 :=
  SingleCatalog.placed _ c70043e2fc489ef72 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @ca452fc8498a6b59d) (by decide)

theorem cab73974c4147e596 : Universal (edge c5806b6cdb00745f1) 17 :=
  by_window ([ca199386c1a388b9c, c6e09fc4967429646] : List (Rule (edge c5806b6cdb00745f1))).get 17 0 8 (by decide) (by decide)

def c92d4777b0fd3c682 : Rule (edge c5fbc29a3788d6410) :=
  labelled_rule c5fbc29a3788d6410 c6908af8c87dfe9b6 c350a1c06a9d2a5de ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @c661bd558b1f9d1f6) (by decide) (by decide)

theorem c8e87d40b065381d5 : Universal (edge c9bf8f77a3e1fb585) 20 :=
  combine_pieces c9bf8f77a3e1fb585 cee0840feb33d6320 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c70bf5068555a84d2) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ca198b8e807952c3a : Universal (edge cf7ad2e7df76d851c) 16 :=
  combine_pieces cf7ad2e7df76d851c c8184663535f1e7f7 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    16 2 (by exact @c172820bc2a483840) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c1e343bab096b98bd : Universal (edge cb0ba0a4da4ca6260) 16 :=
  combine_pieces cb0ba0a4da4ca6260 c8184663535f1e7f7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @c172820bc2a483840) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c36501fccec0a3c49 : Universal (edge cf0e9fb62e807a149) 15 :=
  combine_pieces cf0e9fb62e807a149 cabf56b23bce27e6f cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 2 (by exact @c06a32dedc87f2fa4) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c319f561de5aa439c : Universal (edge c8cdac47cc4e5eb49) 12 :=
  by_window ([c5e381e0afc090c8a, c98f04b90be0140df] : List (Rule (edge c8cdac47cc4e5eb49))).get 12 0 5 (by decide) (by decide)

def ca9e7a6e5032ed3c7 : Rule (edge c1506fa25ce83e12d) :=
  labelled_rule c1506fa25ce83e12d c6908af8c87dfe9b6 c394433831b5035d4 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @cad6b16d14ebaaee9) (by exact @c3a2bd80c20d40ca5) (by decide) (by decide)

theorem c87e121134691448f : Universal (edge ce52479dcfc03f90c) 24 := by
  intro V _ R law room; exact single cea39427a1131a740 R law (by change 24≤_; omega)

theorem cb5f32e166b63f324 : Universal (edge cc5147e45f0c213a6) 26 := by
  intro V _ R law room; exact single c9bb9ca23a86039fa R law (by change 26≤_; omega)

theorem c16c3dc7e05777df6 : Universal (edge c4c369430097f44ef) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4c369430097f44ef))).get ([ccf4e35dafcc887fe] : List (PortOrder.Rule (edge c4c369430097f44ef))).get 28 14 (by decide) (by decide) (by decide)

theorem c7185f75e360a649e : Universal (edge c2a2ffa862aea7601) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2a2ffa862aea7601))).get ([ccafaf2bf6f9ea6d0] : List (PortOrder.Rule (edge c2a2ffa862aea7601))).get 30 15 (by decide) (by decide) (by decide)

theorem c62644056fa1da9d8 : Universal (edge c84c7cb135c708918) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c84c7cb135c708918))).get ([cee18b090a9b79398] : List (PortOrder.Rule (edge c84c7cb135c708918))).get 32 16 (by decide) (by decide) (by decide)

theorem c6b2cd11f47895cbd : Universal (edge c86bfc3ed26eb7a3e) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c86bfc3ed26eb7a3e))).get ([cc67559231c3aaabb] : List (PortOrder.Rule (edge c86bfc3ed26eb7a3e))).get 34 17 (by decide) (by decide) (by decide)

theorem ca9f472687002ff3c : Universal (edge c49ff0b42b1625909) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c49ff0b42b1625909))).get ([cb28263a7b541265b] : List (PortOrder.Rule (edge c49ff0b42b1625909))).get 36 18 (by decide) (by decide) (by decide)

theorem cfe3be5069ffcf94e : Universal (edge cf63568bdeb8e6784) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf63568bdeb8e6784))).get ([cb3f319f936210ca3] : List (PortOrder.Rule (edge cf63568bdeb8e6784))).get 38 19 (by decide) (by decide) (by decide)

theorem c8f7e0a025e0bff76 : Universal (edge c5978c1f8f9a46179) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5978c1f8f9a46179))).get ([c2ab155cbd236c278] : List (PortOrder.Rule (edge c5978c1f8f9a46179))).get 40 20 (by decide) (by decide) (by decide)

theorem cba2d6e2b824d27c2 : Universal (edge c187a259800ffd488) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c187a259800ffd488))).get ([c7b2ab08eac3235e3] : List (PortOrder.Rule (edge c187a259800ffd488))).get 42 21 (by decide) (by decide) (by decide)

theorem c4b9282b9b9e4b7c3 : Universal (edge c2ebaa909fcaabdd3) 16 :=
  LeafCertificates.relabel c2ebaa909fcaabdd3 c862c80419a7200aa ([0, 1, 2, 3, 12, 11, 13, 14, 8, 9, 10, 5, 4, 6, 7]).get true (by decide) (by decide) (by exact @c5d9c70f270927f4f) (by decide)

theorem ca1552a9d6cb6dc29 : Universal (edge c7ce723727a6da5ac) 16 :=
  by_window ([c71adfbc9eee0282f, c984ad1845a7ffcd3] : List (Rule (edge c7ce723727a6da5ac))).get 16 0 8 (by decide) (by decide)

def c2ca89c7c93033264 : Rule (edge c64b5383f07ca7d80) :=
  labelled_rule c64b5383f07ca7d80 c22ecd09ed51dfb0a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c1833265cb09e1a15) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c668fbb939af4e5fb : Rule (edge c8fb28ac1907432be) :=
  labelled_rule c8fb28ac1907432be cb6923bc2b7f73fab c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c791b12ad04290079) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem caf6d48267321d63b : Universal (edge c6f55f32aff069fa4) 19 :=
  by_window ([cdd149637ffeb6f8b, ce649010dbd4e11c6] : List (Rule (edge c6f55f32aff069fa4))).get 19 2 8 (by decide) (by decide)

def cd853652344714e11 : Rule (edge c06585c6fde28828a) :=
  labelled_rule c06585c6fde28828a ce8b909066ad5d0eb c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c6f647bf482c83273) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c61a226f692faf715 : Universal (edge c7fd4d11aa2f69140) 20 :=
  combine_pieces c7fd4d11aa2f69140 c4ea8858c7f33a06a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @cfb9fb0f1ed26a933) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c8819cc11232c5e04 : Rule (edge c13fba1681a8281fe) :=
  labelled_rule c13fba1681a8281fe c6908af8c87dfe9b6 cc8ae086107014b1b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @cad6b16d14ebaaee9) (by exact @cb5f9bff65aff33bc) (by decide) (by decide)

def c87fb8c2a77637d1e : Rule (edge c857cb926cca15804) :=
  labelled_rule c857cb926cca15804 c3c411199a55fbbd8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c116c1f1c82b7fd10) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce21f5293e6967c17 : Rule (edge c2c259186e4a12b08) :=
  labelled_rule c2c259186e4a12b08 c980369e05ed639a9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    21 0 (by exact @cbda3d0cc6a150b80) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ca1faba367446f6f9 : PortOrder.Rule (edge c2c259186e4a12b08) :=
  PortOrder.labelled c2c259186e4a12b08 (PortOrder.four 3 0 16 0) (PortOrder.four 4 0 17 0) (PortOrder.four 20 0 17 0)
    (PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 ced01a567011fdf34 c506505ea77394bb5) (PortOrder.four_bounds c6908af8c87dfe9b6 c506505ea77394bb5 ced01a567011fdf34 c506505ea77394bb5 (by exact @cad6b16d14ebaaee9) (by exact @c7227043c9b76d235) (by exact @c5a5f8c13bd52bd7b) (by exact @c7227043c9b76d235))
    cad3cb23edd39d283 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2c259186e4a12b08.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 ced01a567011fdf34 c506505ea77394bb5) p)) (cad3cb23edd39d283 e.1) (cad3cb23edd39d283 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c04bede3c749b69df : Rule (edge c69ac80ed290e1035) :=
  labelled_rule c69ac80ed290e1035 c5d3adb4b760938f1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c2bf6318fa4033346) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc3ef7390bc580ffb : Rule (edge cfad0b32d153015d7) :=
  labelled_rule cfad0b32d153015d7 c506505ea77394bb5 cea9261e745a812cf ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c85f02567cc3e2596) (by decide) (by decide)

theorem cb09c95d74feb5699 : Universal (edge cd788cbd613ed6a54) 13 :=
  combine_pieces cd788cbd613ed6a54 cea9261e745a812cf c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @c85f02567cc3e2596) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c2296ae1cb94870c4 : Universal (edge c39dabd682956e400) 11 :=
  combine_pieces c39dabd682956e400 c394433831b5035d4 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @c3a2bd80c20d40ca5) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c6de0d0265f23fd45 : Rule (edge cf27178c9514f53ca) :=
  labelled_rule cf27178c9514f53ca c3915638b820f4a9d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @ca97b77c0e8afd5bd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd418421067d03a3d : Universal (edge c7f0d9d41034f0264) 17 :=
  by_window ([c562ec5abea141acb, c522fbd8dc6ff1f51, cf5301488ea8ffa9c] : List (Rule (edge c7f0d9d41034f0264))).get 17 0 8 (by decide) (by decide)

def c528fbbe1da97990e : Rule (edge cd0863b6e06ca0d03) :=
  labelled_rule cd0863b6e06ca0d03 c506505ea77394bb5 c632f9bfa9345e375 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @ca85c91b1deaf68ab) (by decide) (by decide)

def cc54bc1ce844fd26f : Rule (edge cc1537c63e42de6bf) :=
  labelled_rule cc1537c63e42de6bf c2608739a82ffa744 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c2a419ea2660e0679) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2bf5d3d073625389 : Universal (edge c83b7d2ef011c58c9) 20 :=
  by_window ([c41c92524840fab26, c509c401410df964c] : List (Rule (edge c83b7d2ef011c58c9))).get 20 2 8 (by decide) (by decide)

def c314aee9a2651eb59 : Rule (edge c471afcd4a251f62b) :=
  labelled_rule c471afcd4a251f62b c6908af8c87dfe9b6 c46e7c36033359cc1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @cad6b16d14ebaaee9) (by exact @cf6753a6e75ad8975) (by decide) (by decide)

theorem c7c2dd3f61c0fb0cb : Universal (edge c1b980e2bb628b7e6) 17 :=
  combine_pieces c1b980e2bb628b7e6 c46e7c36033359cc1 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @cf6753a6e75ad8975) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c060c024d86a23a9b : Rule (edge c7830f5e0d1378aad) :=
  labelled_rule c7830f5e0d1378aad cd59d0bf79f885cb9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cb3c385895254840b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9461db3163c80573 : Universal (edge cd2361e3a8679521f) 17 :=
  by_window ([c2ad341af2c0648d4, c83ad745a903a5cf7, caba1c41db60c10bf] : List (Rule (edge cd2361e3a8679521f))).get 17 0 8 (by decide) (by decide)

theorem c6aff3153176b89ee : Universal (edge c052a29ac1a5d3e1f) 20 :=
  by_window ([c51afba2526c7e2ae, c898eb890a6f7657e] : List (Rule (edge c052a29ac1a5d3e1f))).get 20 2 8 (by decide) (by decide)

def c4f04b22c91b10b20 : Rule (edge cfd88a044103c0d8e) :=
  labelled_rule cfd88a044103c0d8e c506505ea77394bb5 c971c9f147fe976f1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c4e9b08a917f2dfb6) (by decide) (by decide)

def c0a34696cd20178d8 : Rule (edge cfd88a044103c0d8e) :=
  labelled_rule cfd88a044103c0d8e c1fbf6d32ad0cb882 cabf56b23bce27e6f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 15 (by exact @cb9ea8b28f7e03af2) (by exact @c06a32dedc87f2fa4) (by decide) (by decide)

theorem ccdbf6262d0e56431 : Universal (edge cc729fcb190d571fc) 24 := by
  intro V _ R law room; exact single cc2a3142f9472b410 R law (by change 24≤_; omega)

theorem c953be138439a3519 : Universal (edge cce5ed9f6e98f6257) 26 := by
  intro V _ R law room; exact single c312723d0027e7105 R law (by change 26≤_; omega)

theorem c0bc08842864355ce : Universal (edge c173ca9b6b1d7dd9f) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c173ca9b6b1d7dd9f))).get ([c96f388293a11d02c] : List (PortOrder.Rule (edge c173ca9b6b1d7dd9f))).get 28 14 (by decide) (by decide) (by decide)

theorem c6a3e1a8764061413 : Universal (edge ce42011e9f9e7f2cc) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce42011e9f9e7f2cc))).get ([cf4e181263d21dcb4] : List (PortOrder.Rule (edge ce42011e9f9e7f2cc))).get 30 15 (by decide) (by decide) (by decide)

theorem c5e044f5bfc14d112 : Universal (edge cb2b67d78d2e447de) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb2b67d78d2e447de))).get ([c3dcb56629a292ebd] : List (PortOrder.Rule (edge cb2b67d78d2e447de))).get 32 16 (by decide) (by decide) (by decide)

theorem c308d4692e0174547 : Universal (edge c3fe4d34945c0676c) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3fe4d34945c0676c))).get ([c8a104029789883c8] : List (PortOrder.Rule (edge c3fe4d34945c0676c))).get 34 17 (by decide) (by decide) (by decide)

theorem cb3d49482d1e939ce : Universal (edge cdd0d1a567a261d5c) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdd0d1a567a261d5c))).get ([c6e87f6bfb66af3f5] : List (PortOrder.Rule (edge cdd0d1a567a261d5c))).get 36 18 (by decide) (by decide) (by decide)

theorem cee967049b59a4888 : Universal (edge cc70ba97c5404b7ce) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc70ba97c5404b7ce))).get ([c2145e33437bf8981] : List (PortOrder.Rule (edge cc70ba97c5404b7ce))).get 38 19 (by decide) (by decide) (by decide)

theorem c771d538b5ddb4528 : Universal (edge cbd7c14cdbb766ef4) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbd7c14cdbb766ef4))).get ([ceca424f112b25c98] : List (PortOrder.Rule (edge cbd7c14cdbb766ef4))).get 40 20 (by decide) (by decide) (by decide)

theorem c5f35a2394f65e807 : Universal (edge c89fc9544e61f9f36) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c89fc9544e61f9f36))).get ([cce4d390283453b09] : List (PortOrder.Rule (edge c89fc9544e61f9f36))).get 42 21 (by decide) (by decide) (by decide)

theorem s60r0t0 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 0 0) 30 :=
  SingleCatalog.placed _ c4f2e55b7a784c25f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c922d7b0f348a2bf7) (by decide)

theorem c273118a42dd8ae7d : Universal (edge c77fe58373080b69a) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c77fe58373080b69a))).get ([c4e0e37224b15cc9c] : List (PortOrder.Rule (edge c77fe58373080b69a))).get 32 16 (by decide) (by decide) (by decide)

theorem cd2bcdff0488b45d4 : Universal (edge c35a0d103dd7367fb) 18 :=
  LeafCertificates.relabel c35a0d103dd7367fb c614f91938b18e7b8 ([0, 12, 13, 14, 6, 5, 7, 8, 1, 2, 3, 4, 9, 10, 11, 15, 16]).get false (by decide) (by decide) (by exact @c6eb8fc974df0da7c) (by decide)

def c96b6101e236de7b3 : Rule (edge c14744918a1aa22a1) :=
  labelled_rule c14744918a1aa22a1 c506505ea77394bb5 cb9631ee6a3b003a4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c628a790feb2fad67) (by decide) (by decide)

theorem cc0a9404349cb0c1b : Universal (edge c084ff2ae8f7c7cd1) 19 :=
  LeafCertificates.relabel c084ff2ae8f7c7cd1 cb46239f4b72304b2 ([0, 12, 13, 14, 6, 5, 7, 8, 1, 2, 3, 4, 9, 10, 11, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8ae5dc1164a43b04) (by decide)

def c99cf5a671e16bc70 : Rule (edge c138fb6c82ec67adf) :=
  labelled_rule c138fb6c82ec67adf c506505ea77394bb5 cb8d2493fb823c366 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c8e8106048fe74d80) (by decide) (by decide)

theorem c553c9da851d1970b : Universal (edge c606d49220851fba1) 20 :=
  LeafCertificates.relabel c606d49220851fba1 ce4065bc6f629fa01 ([0, 12, 13, 14, 6, 5, 7, 8, 1, 2, 3, 4, 9, 10, 11, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @cea97f5a39edba53c) (by decide)

theorem c8a53e640db751843 : Universal (edge c34a15cb9172a2857) 20 :=
  combine_pieces c34a15cb9172a2857 cbd17f4744f72641a ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @c657405c605488888) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c6a66d321d774adae : Universal (edge c8461588ef5e3c96d) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8461588ef5e3c96d))).get ([cc06b55e961db7ef3] : List (PortOrder.Rule (edge c8461588ef5e3c96d))).get 40 20 (by decide) (by decide) (by decide)

theorem c73c115c1bfeceabb : Universal (edge c5ac40efc03c708f8) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5ac40efc03c708f8))).get ([c69abfa65809d3125, c3bfc0c43cd41a09d, ceb48cb1fa4ffb58a] : List (PortOrder.Rule (edge c5ac40efc03c708f8))).get 31 15 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x07
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c7de5aa66c3703eb0 : Universal (edge c9cdd84ee7e7a0f6c) 22 :=
  PortOrder.by_crossing ([cbad0db324c0500c4] : List (Rule (edge c9cdd84ee7e7a0f6c))).get ([c1b54a7f6dd2267b1] : List (PortOrder.Rule (edge c9cdd84ee7e7a0f6c))).get 22 11 (by decide) (by decide) (by decide)

theorem c043ea903eb0fb683 : Universal (edge c178ec30326b22b13) 14 :=
  combine_pieces c178ec30326b22b13 cf62085cb20f99b0f caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 6 (by exact @c8a25717cdad9f157) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c4a060c4d988e9204 : Rule (edge c3ff68782138a0156) :=
  labelled_rule c3ff68782138a0156 ce7958b67b4d8b11b c3c222706d23b9d13 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 13 (by exact @c61f5e214561d07a1) (by exact @c2a9fdd8c29476746) (by decide) (by decide)

theorem c354f8de903add76b : Universal (edge c8986322f56e6a9f2) 12 :=
  by_window ([c7459eb222e187071, c49cdf7b8c0f643b5, caf9681db5c701fc1] : List (Rule (edge c8986322f56e6a9f2))).get 12 0 5 (by decide) (by decide)

theorem c9111b5a1a91b3cf4 : Universal (edge c63f00cc13d1310ad) 16 :=
  combine_pieces c63f00cc13d1310ad c8aec74421afabc8f caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @cdb626d41bc0cdceb) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def ceefc6411092bb30d : Rule (edge c4423a36a263db833) :=
  labelled_rule c4423a36a263db833 c506505ea77394bb5 cc5ce87bc4846afc8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c766c0232004c6457) (by decide) (by decide)

def c8fdf4cdb06ad8b47 : Rule (edge ce599af90d21574f1) :=
  labelled_rule ce599af90d21574f1 c3e2bf66ed6b41059 c747456c520e9f640 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 19 (by exact @ce785ef0f05a6bdac) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem cbfcd675c82133bfa : Universal (edge c1d65abdcc87714e1) 19 :=
  combine_pieces c1d65abdcc87714e1 cdc11cbfe32f5d516 c7f3268912eff58f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 14 (by exact @cfad4b4f154018f3f) (by exact @cbe5a0e2f3ec4d0cd) (by decide) (by decide)

theorem cf1aab8bda1cd51fa : Universal (edge c1d5de041b9d063db) 14 :=
  LeafCertificates.relabel c1d5de041b9d063db ca8b6a3cbbdf3cb93 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @ceab3c2c9dd31e21a) (by decide)

theorem c865f1aa13de78f38 : Universal (edge cfa4a22bafa3579ac) 16 :=
  LeafCertificates.relabel cfa4a22bafa3579ac c7efa76190f4c6625 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @c107925af39f77ddb) (by decide)

theorem c6af20577b68d44e9 : Universal (edge c25267734f7f7c677) 18 :=
  combine_pieces c25267734f7f7c677 c0c45fca790d3561d cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 8 (by exact @c93ef76c701161984) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem cb32a22828f8f075d : Universal (edge c3e21c76e836f7817) 19 :=
  combine_pieces c3e21c76e836f7817 c8d09f03e8ac59138 cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 8 (by exact @cca6c97a382befc21) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem c166b796db72d3e7d : Universal (edge c187e6b06ffe5fd24) 13 :=
  combine_pieces c187e6b06ffe5fd24 c8b12616b42e581fe c74f2fd5e23d30d90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    13 4 (by exact @cbe4fc03f292d2172) (by exact @c6ea225e13250ad2f) (by decide) (by decide)

def cbd9d12fcd3c570de : Rule (edge cb636cbaa71070ae1) :=
  labelled_rule cb636cbaa71070ae1 ce7958b67b4d8b11b c6a2a73cc69847c07 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7)]).get
    4 11 (by exact @c61f5e214561d07a1) (by exact @cd2ff7aa977527d65) (by decide) (by decide)

def c485df94b55805a2f : Rule (edge cdcec30c02fc4b14b) :=
  labelled_rule cdcec30c02fc4b14b c950e2680d78b690a c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 19 (by exact @c36c912e33654c194) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem c212c15dbb438eba6 : Universal (edge c27e017769b112ad4) 18 :=
  combine_pieces c27e017769b112ad4 ca2bb61f200a52868 cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 8 (by exact @c78fb8be97969d509) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

theorem cc0a3d7af04a09651 : Universal (edge c260f84785996e621) 14 :=
  LeafCertificates.relabel c260f84785996e621 cfe0eaac91aeb3dd8 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c239fc06f7f34e465) (by decide)

def cb01b868c722ddd29 : Rule (edge cdaf3337da0a03e03) :=
  labelled_rule cdaf3337da0a03e03 c56564ef2388858fc c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c51235d78bd43c281) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce556cc3a2cc8a19d : Universal (edge cc3cd7c8f5f806e63) 16 :=
  LeafCertificates.relabel cc3cd7c8f5f806e63 ceda454f7bf93fa49 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cf0886c772354fb69) (by decide)

theorem c31f28e5332744045 : Universal (edge cd55800ff2bbed7ce) 21 :=
  LeafCertificates.relabel cd55800ff2bbed7ce c4df6ac53fa6cc7c9 ([0, 1, 2, 3, 4, 5, 8, 7, 6, 15, 16, 11, 12, 13, 14, 9, 10, 17]).get true (by decide) (by decide) (by exact @c3fda90ba299b9b96) (by decide)

theorem c9ea4b00359b1bdbb : Universal (edge cacdaea66f3f3996b) 17 :=
  LeafCertificates.relabel cacdaea66f3f3996b c458979d1229cca63 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cef712aba9b3e1779) (by decide)

theorem ce5e8d33b1f2cf221 : Universal (edge cbd2d4712b9cbdd86) 17 :=
  by_window ([ccb76e98d132ff074, c4c3591b7921127d4, c4811756b0b3d2e25] : List (Rule (edge cbd2d4712b9cbdd86))).get 17 0 8 (by decide) (by decide)

theorem c479811ac3d7e2aab : Universal (edge c612794870c457478) 16 :=
  by_window ([c5b06c5a2743e7b11, c07b970c2f5699312] : List (Rule (edge c612794870c457478))).get 16 0 8 (by decide) (by decide)

def cab0157277f5ee4f3 : Rule (edge cec4649e2d1427457) :=
  labelled_rule cec4649e2d1427457 ca7041f2c8a3cbc40 c8aec74421afabc8f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    6 14 (by exact @c7ef576e8d13563da) (by exact @cdb626d41bc0cdceb) (by decide) (by decide)

noncomputable def c33a1b8d7fbc15a28 : PortOrder.Rule (edge c3bbb6cc86dedfcbd) :=
  PortOrder.labelled c3bbb6cc86dedfcbd (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c458a92dd1a28a6fa c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c458a92dd1a28a6fa c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c44a3d148f51983e6) (by exact @c7227043c9b76d235))
    ca4f314ad7a07f2b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3bbb6cc86dedfcbd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c458a92dd1a28a6fa c506505ea77394bb5) p)) (ca4f314ad7a07f2b7 e.1) (ca4f314ad7a07f2b7 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cda8f57436b91db52 : Universal (edge c8473d966dc74a768) 16 :=
  by_window ([c40e5e7a71170bc99, c45d1543d217d81f5, cf0d614a245986392] : List (Rule (edge c8473d966dc74a768))).get 16 0 8 (by decide) (by decide)

theorem ca1f2255154be8b28 : Universal (edge ce73fe5fdf5257769) 14 :=
  combine_pieces ce73fe5fdf5257769 c41056e094091da24 c74f2fd5e23d30d90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    14 4 (by exact @c7da7725d8e1b7b69) (by exact @c6ea225e13250ad2f) (by decide) (by decide)

noncomputable def c0fec15e1823881f8 : PortOrder.Rule (edge cc9c8a99a248832d7) :=
  PortOrder.labelled cc9c8a99a248832d7 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 14 0) (PortOrder.four 15 0 14 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c9944ac2178b4f847 c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c9944ac2178b4f847 c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c6a7818f28b6d8171) (by exact @c7227043c9b76d235))
    c9c1416dccfeb43cd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc9c8a99a248832d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c9944ac2178b4f847 c506505ea77394bb5) p)) (c9c1416dccfeb43cd e.1) (c9c1416dccfeb43cd e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c684b73bf9e154516 : Universal (edge cf97fc322ae505284) 8 :=
  combine_pieces cf97fc322ae505284 cb8bf69b3b29d7392 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @cebb97a9eb5e1b73f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c6a352724b54ecb9c : Universal (edge c0af02ae11bbce23e) 24 := by
  intro V _ R law room; exact single cd4d19266fea8e891 R law (by change 24≤_; omega)

theorem c8c2b82140a1e1d3f : Universal (edge c5fb09bc635e9f2b5) 8 :=
  LeafCertificates.relabel c5fb09bc635e9f2b5 cb8bf69b3b29d7392 ([5, 4, 1, 2, 3, 0, 6]).get false (by decide) (by decide) (by exact @cebb97a9eb5e1b73f) (by decide)

theorem c44340bdd25c5c335 : Universal (edge ce396d2c56d7a8d69) 10 :=
  LeafCertificates.relabel ce396d2c56d7a8d69 cf62085cb20f99b0f ([1, 2, 3, 0, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @c8a25717cdad9f157) (by decide)

def c63f2115642f19980 : Rule (edge cb45fed082edb3814) :=
  labelled_rule cb45fed082edb3814 c1e0e8ac3d5b83c26 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c3cf73662cda63daf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfffea3c4d00a3aa5 : Universal (edge c6a21788f8745cedc) 12 :=
  combine_pieces c6a21788f8745cedc c86252364db9ccdac c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @c208348113cc9fa1c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ca7ac94f6d4bc2776 : Rule (edge cd72cca997868fb26) :=
  labelled_rule cd72cca997868fb26 c506505ea77394bb5 cf552bf4618d582c2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c5d96a2a89450bf3d) (by decide) (by decide)

theorem c58eeb4f5649667d5 : Universal (edge c75aec5f0167feba1) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c75aec5f0167feba1))).get ([c746788ddd080a551] : List (PortOrder.Rule (edge c75aec5f0167feba1))).get 30 15 (by decide) (by decide) (by decide)

theorem cd1e424aa344c864f : Universal (edge c8bc6cb1cfa4e9750) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8bc6cb1cfa4e9750))).get ([c599b65416a434a42] : List (PortOrder.Rule (edge c8bc6cb1cfa4e9750))).get 32 16 (by decide) (by decide) (by decide)

theorem c9f6be14550304b82 : Universal (edge c328e5bee3c94bb1a) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c328e5bee3c94bb1a))).get ([c775f3d74e412a95d] : List (PortOrder.Rule (edge c328e5bee3c94bb1a))).get 34 17 (by decide) (by decide) (by decide)

theorem c61b9542639bcc099 : Universal (edge cfefa6d4dfddce3d1) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfefa6d4dfddce3d1))).get ([c9f4caf265ff1c4c3] : List (PortOrder.Rule (edge cfefa6d4dfddce3d1))).get 36 18 (by decide) (by decide) (by decide)

theorem c0a352ea4c51521d6 : Universal (edge c38ea988735662d51) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c38ea988735662d51))).get ([ca2c46760cc1d0fdf] : List (PortOrder.Rule (edge c38ea988735662d51))).get 38 19 (by decide) (by decide) (by decide)

def cdea72b88f0c4e97c : Rule (edge c2f18028d7e7b8aa5) :=
  labelled_rule c2f18028d7e7b8aa5 c506505ea77394bb5 c0c15897ad4fbbd03 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c1d71afab3cd7e0be) (by decide) (by decide)

theorem cde680a4ec595ed86 : Universal (edge c374f7746581110f8) 17 :=
  combine_pieces c374f7746581110f8 cdc11cbfe32f5d516 c3c2a04cb83e4f4f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @cfad4b4f154018f3f) (by exact @ce8f5725513b21ff8) (by decide) (by decide)

theorem c4f410d630539d2d8 : Universal (edge cc998e10d0c2cf3de) 18 :=
  combine_pieces cc998e10d0c2cf3de cdc11cbfe32f5d516 c45050d489fe569a7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 13 (by exact @cfad4b4f154018f3f) (by exact @c5015a282f750a33a) (by decide) (by decide)

def cc806470882b06081 : Rule (edge cd686f8f18a1c9573) :=
  labelled_rule cd686f8f18a1c9573 c506505ea77394bb5 ca3c43020ab247655 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cafde8e3c6cdaadaa) (by decide) (by decide)

def c09efd3b705e534d5 : Rule (edge cc693f716b7b3d562) :=
  labelled_rule cc693f716b7b3d562 c506505ea77394bb5 ce961be7d2843e85c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5ae655e97ecf0e36) (by decide) (by decide)

theorem c2b21e96c6d729b8e : Universal (edge c879e55f3b6095d49) 15 :=
  LeafCertificates.relabel c879e55f3b6095d49 c950e2680d78b690a ([4, 0, 1, 2, 3, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c36c912e33654c194) (by decide)

theorem c63bf7fb149f6b104 : Universal (edge c65ce7c6162a7f05b) 17 :=
  LeafCertificates.relabel c65ce7c6162a7f05b c0c45fca790d3561d ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c93ef76c701161984) (by decide)

theorem c9f39d984d8e70168 : Universal (edge c5aa4fac8dbed008d) 19 :=
  LeafCertificates.relabel c5aa4fac8dbed008d c8d09f03e8ac59138 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @cca6c97a382befc21) (by decide)

theorem cefae2568a14f98f0 : Universal (edge c94132070d8ef6f7f) 18 :=
  combine_pieces c94132070d8ef6f7f cdc11cbfe32f5d516 ca55d83db8aee6631 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 13 (by exact @cfad4b4f154018f3f) (by exact @c7efdf3c6052b395b) (by decide) (by decide)

def ce894c6364f99a29e : Rule (edge c683cd59bd911dd8e) :=
  labelled_rule c683cd59bd911dd8e c506505ea77394bb5 cb677dccecb89d482 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c96126ab219fc40fb) (by decide) (by decide)

def cabe2628e8321c17b : Rule (edge c2695755549011152) :=
  labelled_rule c2695755549011152 c506505ea77394bb5 c049c6d05d92628bb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd4359f22835c7f98) (by decide) (by decide)

theorem c3f6bf3d572a03f52 : Universal (edge cf8f783e0b2112f5f) 21 :=
  combine_pieces cf8f783e0b2112f5f c0fe28246241df624 caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @ccf5d0236a83f1637) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem c3e27358ee75b2797 : Universal (edge cd652fcd5f907d8de) 17 :=
  LeafCertificates.relabel cd652fcd5f907d8de ca2bb61f200a52868 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c78fb8be97969d509) (by decide)

def c5b82fbe0336fa742 : Rule (edge c7fee665498fca865) :=
  labelled_rule c7fee665498fca865 c506505ea77394bb5 ce3ceb9594d425321 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cdb97ab7f3fd68392) (by decide) (by decide)

def cac1890d7c4fb5e95 : Rule (edge cf4e75a65743cc82e) :=
  labelled_rule cf4e75a65743cc82e c506505ea77394bb5 cd511e1b586e44d30 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c7d6a07c21d469a19) (by decide) (by decide)

theorem c88a1e8b752e7168e : Universal (edge c284bebdf0eb6df1f) 21 :=
  combine_pieces c284bebdf0eb6df1f c563b7edbeec68fe2 caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @c11b5826010ceabb2) (by exact @c062ab00711f014b5) (by decide) (by decide)

def c455d29057e6f1d51 : Rule (edge c7e14c57b16bb6a54) :=
  labelled_rule c7e14c57b16bb6a54 c506505ea77394bb5 c0fd0a95490ba73c9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cb1e4f78f89a11b42) (by decide) (by decide)

def c52bb745aa11f9740 : Rule (edge c026b57e00e06e10d) :=
  labelled_rule c026b57e00e06e10d cd6c41a565f47e2b9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c06dfe764525ed6ea) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7a4c7ea15653beba : Rule (edge c5d5a3a2de5c4e5a8) :=
  labelled_rule c5d5a3a2de5c4e5a8 c3dfecbfbd709d9e6 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c01c9795bce9c23a0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd28b55004ef080bb : Rule (edge c8c4ce77b6181fa13) :=
  labelled_rule c8c4ce77b6181fa13 c0d7e1d82a27f8aa9 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @ce0e8951c1e8fa941) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cde4c40fc9986954c : Rule (edge c58f0c7f8e8ba9d4c) :=
  labelled_rule c58f0c7f8e8ba9d4c cb281febf73de1a44 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c35b966e8edcc771e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb8c60b0bf7d2fcb5 : Rule (edge c812a9586857f1bb6) :=
  labelled_rule c812a9586857f1bb6 ce200acd9d226e121 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cdf7dd6968907cb8d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce44e0982f9b14b5e : Rule (edge ce623f660072486ad) :=
  labelled_rule ce623f660072486ad cc987f248b28e541d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c58140d3f2971e90e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0b86653bcab46ad0 : Universal (edge ce4fbf2178ade44ee) 10 :=
  combine_pieces ce4fbf2178ade44ee c422e53258900aae1 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @c972a75d83288ddbe) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c8bcb008ee0d1f5c4 : Universal (edge c509b7858954221d5) 17 :=
  LeafCertificates.relabel c509b7858954221d5 c634c63154f912ddf ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @c12ad1893af42e5c6) (by decide)

theorem c3354e650a1a5d74e : Universal (edge ce684a1afbacb8200) 18 :=
  LeafCertificates.relabel ce684a1afbacb8200 c1dd0aae2ca831845 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c102284116d9ba273) (by decide)

theorem c8fd76c4e08ce8f0d : Universal (edge c8ff4c2b653943bda) 19 :=
  LeafCertificates.relabel c8ff4c2b653943bda c2146322074d414db ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @cf2fdd10485cdab7b) (by decide)

def c61c6c5f3594fc40e : Rule (edge cba2a8057d49c44b2) :=
  labelled_rule cba2a8057d49c44b2 c5af1cf32f2c01a59 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cdb8257e55f5cd87f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c00aaebc1d9f596ce : Rule (edge ca0ed7f27983fbc56) :=
  labelled_rule ca0ed7f27983fbc56 ca4c59c573b658e6c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cec1d60857c094bc3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c35f4939d0616f18b : Rule (edge c4efd970d8b3dffd8) :=
  labelled_rule c4efd970d8b3dffd8 c25c1a406361ce692 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c74ebe4f07d1df4b0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd2fbcfb0baf0ce09 : Rule (edge c637d0776f13f120e) :=
  labelled_rule c637d0776f13f120e cc681b1117a8c35b2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c257278b751016114) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c477567d69e9cdba6 : Rule (edge c147907950a1a609b) :=
  labelled_rule c147907950a1a609b c7bbe3dda150f45d2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cec4d236433b54fb3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8cdd5aff6b8a3cdf : Universal (edge c453e0f34c46340ce) 21 :=
  combine_pieces c453e0f34c46340ce c79c1ba42a2237d4c c5b2e08420dea69ba ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 11 (by exact @c95ec20a53d489356) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c6738d22cc718fc08 : Universal (edge cd21aaf6a372bddf9) 20 :=
  combine_pieces cd21aaf6a372bddf9 c362ab4eced231021 c5b2e08420dea69ba ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @c96b69cde6ba01b76) (by exact @c692e1110c6817e6b) (by decide) (by decide)

def c9b1e92fd53530013 : Rule (edge c984fbe2bdbb875da) :=
  labelled_rule c984fbe2bdbb875da c506505ea77394bb5 cb281febf73de1a44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c35b966e8edcc771e) (by decide) (by decide)

def c590ac3c99f8f5f73 : Rule (edge c581813159acbbb07) :=
  labelled_rule c581813159acbbb07 cd864f8e1b7eef9f4 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c501a4aa636a38c0c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7148524ef0f381bb : Universal (edge ccda107469b34eb00) 17 :=
  LeafCertificates.relabel ccda107469b34eb00 cfc857e838eb5b67e ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @c5dc6ef16e5ea0e62) (by decide)

theorem c5428baaf7e0a6991 : Universal (edge c5642a1ed64e9b73b) 18 :=
  LeafCertificates.relabel c5642a1ed64e9b73b c1559c7adcc0f7be9 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c7e96da007f605aac) (by decide)

theorem c3d532df1272cb8f2 : Universal (edge cb749b77562ac5dce) 19 :=
  LeafCertificates.relabel cb749b77562ac5dce c4741e996efb2486e ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c284ac87b680aa6da) (by decide)

def c436ef102c13c7516 : Rule (edge c3612b7712e87636c) :=
  labelled_rule c3612b7712e87636c c0c9f3f860add403a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cf8c06be2dfaf73f0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cff471cffcdc48bf5 : Rule (edge c29fc91b603245672) :=
  labelled_rule c29fc91b603245672 cd84d84bf02045e32 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c40028e7bb6cf3a87) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8ee39690a3076592 : Rule (edge cd405e84df77665fb) :=
  labelled_rule cd405e84df77665fb cd718b41da6ac9de0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c665cc19ed2ac4651) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccc16320b4c901345 : Rule (edge cc3e6dcb408ba82e7) :=
  labelled_rule cc3e6dcb408ba82e7 c9ed29b9d513ded14 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c935a8aa0d04e0eac) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd38afe93faf8b071 : Rule (edge c7fc28466986c7db7) :=
  labelled_rule c7fc28466986c7db7 cb8d0fa6dfcb576de c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ca6df0ff4672fff3c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c69ecf1524510b442 : Universal (edge c62ce82d9a2855e3a) 11 :=
  combine_pieces c62ce82d9a2855e3a c4db0c5360c6b0628 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c98dbd8306b30dfee) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c68b7fa0270fc620d : Universal (edge cddd300ffe1e2db84) 8 :=
  combine_pieces cddd300ffe1e2db84 c799c2a9c2039b151 c1fbf6d32ad0cb882 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1]).get
    8 2 (by exact @cb2d8d0798cef3c69) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem cb4996768497384e8 : Universal (edge c5c957d88f24f347a) 11 :=
  LeafCertificates.relabel c5c957d88f24f347a c6f255d8c9027dbed ([0, 2, 1, 4, 5, 6, 7, 3]).get false (by decide) (by decide) (by exact @c05f3578ca71361f4) (by decide)

theorem cb07d71fd35730482 : Universal (edge c2ec2a50aac31238d) 13 :=
  LeafCertificates.relabel c2ec2a50aac31238d c4ebc77b695fb7bc1 ([0, 1, 8, 7, 9, 10, 11, 3, 4, 5, 6, 2, 12]).get false (by decide) (by decide) (by exact @cd9ef7fc85fce0c0c) (by decide)

theorem ca25c2c45eb76bd83 : Universal (edge c0c55b190286fd888) 9 :=
  combine_pieces c0c55b190286fd888 c799c2a9c2039b151 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @cb2d8d0798cef3c69) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c69eeea4a7a9ca182 : Universal (edge c80666519117c174c) 16 :=
  LeafCertificates.relabel c80666519117c174c ca5bfb18f48cde0c4 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @c9caf94b3a7b3209e) (by decide)

theorem c632674435eb0d2b0 : Universal (edge ca4d6cae4af6e8eb2) 16 :=
  LeafCertificates.relabel ca4d6cae4af6e8eb2 cf7577fc022894bd8 ([1, 0, 7, 8, 9, 10, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @ced35cd7b3b5cdd62) (by decide)

theorem c321575c981503187 : Universal (edge c5b66b184f40cbfac) 17 :=
  LeafCertificates.relabel c5b66b184f40cbfac cc37a004a935797b1 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c5082f7b877e1acb9) (by decide)

theorem c15635ee76894591e : Universal (edge c4acd094d2ea2ce05) 10 :=
  LeafCertificates.relabel c4acd094d2ea2ce05 ccf730f251a41056c ([1, 2, 3, 6, 7, 4, 5, 8, 0]).get true (by decide) (by decide) (by exact @c63c9832acf3813f3) (by decide)

def c2577d4c95bbce35f : Rule (edge ca2f9fbef2cd0f4d3) :=
  labelled_rule ca2f9fbef2cd0f4d3 c4038fb9b25c265fd cbedd94145d867a08 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c9877e800d045fb42) (by decide) (by decide)

def c5e917fa54152d511 : Rule (edge c27ff609500651ef5) :=
  labelled_rule c27ff609500651ef5 c3e2c7fa60d5aaeb4 cb56f6fd01ff6e48e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c269fdb2f7e225371) (by decide) (by decide)

def ca4a59320032ae8c1 : Rule (edge ce00bde5f9608d675) :=
  labelled_rule ce00bde5f9608d675 ce9a9fe1773e586bb cb56f6fd01ff6e48e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c269fdb2f7e225371) (by decide) (by decide)

theorem c8716c5a2eb9b2bd5 : Universal (edge cd44a487641e2fb2c) 14 :=
  combine_pieces cd44a487641e2fb2c c549301e6fb46e2d1 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @cf4f98de3bd896e41) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c58be28693177880f : Rule (edge c5f84e667037c14b3) :=
  labelled_rule c5f84e667037c14b3 c39922b1b82fd3bdd c98ad6947fe5c99a8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c47656cc55d752742) (by decide) (by decide)

theorem c66e50d1fcb6cf416 : Universal (edge cafe2c88c85a17505) 16 :=
  combine_pieces cafe2c88c85a17505 cf780bd4b764f636b c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @c1f04a59d147b9041) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c86834fff6c9e3c6e : Rule (edge c78b625f19ebd75a7) :=
  labelled_rule c78b625f19ebd75a7 c7f26bb9220e70106 c98ad6947fe5c99a8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 4]).get
    8 11 (by exact @ccc703347109a2ab0) (by exact @c47656cc55d752742) (by decide) (by decide)

def c62be5aace9cdca78 : Rule (edge c4e580f8dd0522094) :=
  labelled_rule c4e580f8dd0522094 c5e258d1694c0a8f2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @c42fdb0261f7918b3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c043ccbdd69c4c78c : Rule (edge cc4c396df92b1810a) :=
  labelled_rule cc4c396df92b1810a c7f26bb9220e70106 cb56f6fd01ff6e48e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c269fdb2f7e225371) (by decide) (by decide)

def cb891f1377dcda1da : Rule (edge cd52e86a9d1c5c133) :=
  labelled_rule cd52e86a9d1c5c133 c4781a4657d72e7b6 cde97d9cea5027522 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def cc6225512934d7aa9 : Rule (edge cf6361fa2e89ce4d3) :=
  labelled_rule cf6361fa2e89ce4d3 c1fbf6d32ad0cb882 cde97d9cea5027522 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1]).get
    2 13 (by exact @cb9ea8b28f7e03af2) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def c5485aef95fa54e0d : Rule (edge c736e5de7bf5def87) :=
  labelled_rule c736e5de7bf5def87 c6908af8c87dfe9b6 cde97d9cea5027522 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def cf4bb643092ead262 : Rule (edge c508ef5de181245cf) :=
  labelled_rule c508ef5de181245cf c3e2c7fa60d5aaeb4 cde97d9cea5027522 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def c9d121c7a051ebd51 : Rule (edge caa1e7bba691f5d54) :=
  labelled_rule caa1e7bba691f5d54 ce9a9fe1773e586bb cde97d9cea5027522 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def cc1e478995bdffffd : Rule (edge cc96a71e095146f8c) :=
  labelled_rule cc96a71e095146f8c c21d6b4b6e2e72874 cde97d9cea5027522 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

theorem c19407b2b16aa2298 : Universal (edge cbcf731fac2da7e64) 14 :=
  combine_pieces cbcf731fac2da7e64 c549301e6fb46e2d1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 1 (by exact @cf4f98de3bd896e41) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c498d16cd30c510ed : Rule (edge c4530471bdb61336a) :=
  labelled_rule c4530471bdb61336a ca62d18ca48b3dfa8 cde97d9cea5027522 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @c0438b30a0b68fe7b) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def c57c145b5890dbd08 : Rule (edge c51dbb22147c9b59f) :=
  labelled_rule c51dbb22147c9b59f cf6e31052a120d75e cde97d9cea5027522 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @c7a9b827b73cf5980) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def cae8fe31781f0c7b7 : Rule (edge c90251641c63f1fff) :=
  labelled_rule c90251641c63f1fff c4781a4657d72e7b6 cde97d9cea5027522 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def c581d8a7debef1084 : Rule (edge c735be1c82506dad5) :=
  labelled_rule c735be1c82506dad5 c43118bd6fa0888de c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @ca2bfeb49cb87d931) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cee215ec394ebd702 : Rule (edge c818c729e5627a693) :=
  labelled_rule c818c729e5627a693 c7f26bb9220e70106 cde97d9cea5027522 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

theorem c4e18e8c2a2e88b46 : Universal (edge c4c781342a472695d) 16 :=
  combine_pieces c4c781342a472695d cf780bd4b764f636b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @c1f04a59d147b9041) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce3979374f3c0d234 : Rule (edge c1bacb40f0e5a7152) :=
  labelled_rule c1bacb40f0e5a7152 cab09b8411fb99fe2 cde97d9cea5027522 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @c617e33f5e67ba4b4) (by decide) (by decide)

def c88d1e3e51eedeb18 : Rule (edge cec9ed51f0518e561) :=
  labelled_rule cec9ed51f0518e561 c4781a4657d72e7b6 c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def cda183811efd144df : Rule (edge c7e99dc87d9bc6b4c) :=
  labelled_rule c7e99dc87d9bc6b4c c1fbf6d32ad0cb882 c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1]).get
    2 13 (by exact @cb9ea8b28f7e03af2) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c02cdb35a8930fce9 : Rule (edge ce94e32aa1e9ed520) :=
  labelled_rule ce94e32aa1e9ed520 c6908af8c87dfe9b6 c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def ccd839a4b630e514e : Rule (edge c3a92c4a1c5cb68bc) :=
  labelled_rule c3a92c4a1c5cb68bc c3e2c7fa60d5aaeb4 c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c22080779d6557936 : Rule (edge c0c26fad34954ee2e) :=
  labelled_rule c0c26fad34954ee2e ce9a9fe1773e586bb c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c5875feeef3819c86 : Rule (edge cf48f06565988d5b6) :=
  labelled_rule cf48f06565988d5b6 c21d6b4b6e2e72874 c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def ca2e75259f24825d0 : Rule (edge c6b4ff237659527a5) :=
  labelled_rule c6b4ff237659527a5 c66fe8c4eedcf99b7 c0a2dbd4cfe41978a ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c0e9aa9bc42ae1ad3 : Rule (edge c16fb9ab4540feee8) :=
  labelled_rule c16fb9ab4540feee8 c39922b1b82fd3bdd c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c26ec6ca56b4f6462 : Rule (edge c0e6923febfdf55a8) :=
  labelled_rule c0e6923febfdf55a8 ca62d18ca48b3dfa8 c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @c0438b30a0b68fe7b) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def cc98936579c283e06 : Rule (edge c9103ff74a9aef38d) :=
  labelled_rule c9103ff74a9aef38d cf6e31052a120d75e c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @c7a9b827b73cf5980) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c9839027d0820166e : Rule (edge c510a1c125df20bf2) :=
  labelled_rule c510a1c125df20bf2 c4781a4657d72e7b6 c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def ce2b5968a79da6cc2 : Rule (edge c4fad85c96f687aba) :=
  labelled_rule c4fad85c96f687aba c7f26bb9220e70106 c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c7fe1d0d862707397 : Rule (edge c8e752f861ffc8369) :=
  labelled_rule c8e752f861ffc8369 c39922b1b82fd3bdd c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

theorem c58b04014dde1a733 : Universal (PendantPivot.Forward (edge c3be68dfff1bee392) {1} 0) 23 :=
  SingleCatalog.placed _ c27bd19cb09b7d512 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) false (by decide) (by decide) (by exact @c5ae10ead752ea56b) (by decide)

def c3cfe6e7ab1bd74db : Rule (edge cc08c703c105f1532) :=
  labelled_rule cc08c703c105f1532 cab09b8411fb99fe2 c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def cacb73421fa6b9ff9 : Rule (edge c6c87263462ae6b2f) :=
  labelled_rule c6c87263462ae6b2f ca282e1e1c9e3dbd2 c0a2dbd4cfe41978a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5]).get
    9 13 (by exact @cc5ecbedd8b054a9b) (by exact @cc8936d785f4ff0a8) (by decide) (by decide)

def c1230fc51ee7dd7db : Rule (edge c29226e1292f35839) :=
  labelled_rule c29226e1292f35839 ce2bb8a611b15c87e c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @c50205e3e4f26fe1a) (by exact @c23283b870e88006f) (by decide) (by decide)

def c22feab368a0fcce4 : Rule (edge c5fdd4ea968c50115) :=
  labelled_rule c5fdd4ea968c50115 ce2bb8a611b15c87e c318e866e782d32cc ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @c50205e3e4f26fe1a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c1e4a11ee991d0595 : Universal (edge c1ce7f54c0d945578) 8 :=
  LeafCertificates.relabel c1ce7f54c0d945578 c799c2a9c2039b151 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @cb2d8d0798cef3c69) (by decide)

theorem c5fdc2efb51da1863 : Universal (edge c5da10f951d3ca17b) 9 :=
  LeafCertificates.relabel c5da10f951d3ca17b c386e92ceb651f8fa ([0, 4, 5, 7, 6, 1, 2, 3]).get true (by decide) (by decide) (by exact @c1e1fde2794a7e4d5) (by decide)

def c7803bdebb9f33d66 : Rule (edge c5fdd4ea968c50115) :=
  labelled_rule c5fdd4ea968c50115 c0e0c832e3808a737 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    9 3 (by exact @c380e4e26220d8fa8) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c9d146d5625cdf34b : Universal (edge c1b4238bcf3e571ac) 16 :=
  combine_pieces c1b4238bcf3e571ac cc7956937380d8bb7 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @c45e9d65fcaf2ca6b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5b37c2b95efea340 : Universal (edge ce37b93d368292023) 14 :=
  LeafCertificates.relabel ce37b93d368292023 c543d5f2c46656922 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cdafbacf7034399ae) (by decide)

theorem c15d6d40a01ed2725 : Universal (edge ce94c0bf139a3cb10) 17 :=
  by_window ([cd20a73354fc7521a, c8853f1ef19b86726, ce9b2b4a1c41f893e] : List (Rule (edge ce94c0bf139a3cb10))).get 17 0 8 (by decide) (by decide)

theorem cd738a1ef9cfe3af9 : Universal (edge c473c8a4ae0735db7) 11 :=
  combine_pieces c473c8a4ae0735db7 c75a2668947f1a0ea c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @c36f2e1e91964af3f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cc5549129ce425f90 : Rule (edge cd4732f15538a08bd) :=
  labelled_rule cd4732f15538a08bd c4d5763c17e694970 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @c5d47bae03d533f18) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c8f1d527c4ad553b5 : Universal (edge cb2a50d29f249d7bd) 11 :=
  LeafCertificates.relabel cb2a50d29f249d7bd c6a2a73cc69847c07 ([0, 2, 3, 7, 4, 5, 6, 1]).get false (by decide) (by decide) (by exact @cd2ff7aa977527d65) (by decide)

def c143238d833bb9043 : Rule (edge ce5568b230f5978ae) :=
  labelled_rule ce5568b230f5978ae c506505ea77394bb5 ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def c83f62212e685bf8f : Rule (edge cef7a1df44861bec5) :=
  labelled_rule cef7a1df44861bec5 c6908af8c87dfe9b6 ced7a0b04f42ac413 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def c2ba02f444afe967b : Rule (edge c734086988003d6cb) :=
  labelled_rule c734086988003d6cb c3e2c7fa60d5aaeb4 ced7a0b04f42ac413 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def c18429469c437e1aa : Rule (edge c119ff37259a22ece) :=
  labelled_rule c119ff37259a22ece ce9a9fe1773e586bb ced7a0b04f42ac413 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def c085304a9ead6bfa8 : Rule (edge ca5bc13c7b41bafc3) :=
  labelled_rule ca5bc13c7b41bafc3 c21d6b4b6e2e72874 ced7a0b04f42ac413 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def c443b9e1be706bfc4 : Rule (edge c70ef7155e6c95516) :=
  labelled_rule c70ef7155e6c95516 c66fe8c4eedcf99b7 ced7a0b04f42ac413 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @c2646d2c32328cff8) (by decide) (by decide)

theorem c88991c267e5bc294 : Universal (edge c22f3550ab643ad1a) 16 :=
  by_window ([ce12f1c0684adfa8d, ce236c48b9d92997b] : List (Rule (edge c22f3550ab643ad1a))).get 16 6 0 (by decide) (by decide)

theorem c1b7d548bba3669c4 : Universal (edge ca24a3d308bf76cd7) 15 :=
  by_window ([c58706dfd3e463a9c, ce2ae8802d8978c3e] : List (Rule (edge ca24a3d308bf76cd7))).get 15 6 0 (by decide) (by decide)

def c4a5041392986d721 : Rule (edge c6d05ee82252188c6) :=
  labelled_rule c6d05ee82252188c6 c39922b1b82fd3bdd ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c2646d2c32328cff8) (by decide) (by decide)

theorem c5ae4b0aa1b378bfa : Universal (edge c2b1d79bc6e699aec) 12 :=
  combine_pieces c2b1d79bc6e699aec c4d5763c17e694970 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @c5d47bae03d533f18) (by exact @c23283b870e88006f) (by decide) (by decide)

def c70b906d7d7023e67 : Rule (edge c8303cb4b20d2727d) :=
  labelled_rule c8303cb4b20d2727d c7f26bb9220e70106 ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c2646d2c32328cff8) (by decide) (by decide)

theorem c33f23b62ea21e96a : Universal (edge c72f7e19b8486f95d) 20 :=
  combine_pieces c72f7e19b8486f95d cd2e9b6fb3d092c68 c5621412ea5c38f06 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 9 (by exact @c45dcbb1cc76125d4) (by exact @ce736c2b30c4ebdd2) (by decide) (by decide)

def c452a813ee17ea7f1 : Rule (edge cacab606050b6b8d0) :=
  labelled_rule cacab606050b6b8d0 c7517c4eb6b9365ab ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def ce03736cf59306365 : Rule (edge c574004c967cab39a) :=
  labelled_rule c574004c967cab39a c69d8d0d152c89ee5 ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def c32b7f1f6f90353d6 : Rule (edge c4782b82370f0186e) :=
  labelled_rule c4782b82370f0186e cab09b8411fb99fe2 ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @c2646d2c32328cff8) (by decide) (by decide)

def cfe1e34075cb050b8 : Rule (edge c3372294284d092cc) :=
  labelled_rule c3372294284d092cc ca282e1e1c9e3dbd2 ced7a0b04f42ac413 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 13 (by exact @cc5ecbedd8b054a9b) (by exact @c2646d2c32328cff8) (by decide) (by decide)

theorem cdb6473258d0e9f2e : Universal (edge c2ff32872b45e9ed8) 12 :=
  LeafCertificates.relabel c2ff32872b45e9ed8 c4d5763c17e694970 ([0, 2, 3, 4, 5, 6, 7, 1]).get true (by decide) (by decide) (by exact @c5d47bae03d533f18) (by decide)

def c4c522b27a407d124 : Rule (edge c4a4f83caaf5b1981) :=
  labelled_rule c4a4f83caaf5b1981 c39922b1b82fd3bdd c5eba1c969370e1bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def c19022bbf3b33d3e5 : Rule (edge c91b93806298862cf) :=
  labelled_rule c91b93806298862cf c318e866e782d32cc cc7956937380d8bb7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c45e9d65fcaf2ca6b) (by decide) (by decide)

def c35e3bfa24a793670 : Rule (edge c8663da26e4bb7600) :=
  labelled_rule c8663da26e4bb7600 c333a878e83ea8d96 c5459bbb4b33b7788 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c12189c0912f52bf3) (by decide) (by decide)

def c33e33cf9a29c5a14 : Rule (edge c77d41f9b33101ba5) :=
  labelled_rule c77d41f9b33101ba5 c318e866e782d32cc c1961079bacf5ec7f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @c396aaedd1f2dbe1f) (by decide) (by decide)

theorem cf61d12c63592e269 : Universal (edge ca8466c443c5d5c62) 9 :=
  LeafCertificates.relabel ca8466c443c5d5c62 c3977dcc43dce80e1 ([2, 0, 1, 4, 5, 3, 6]).get true (by decide) (by decide) (by exact @ce936bd4adad02a2d) (by decide)

def c803d3f34f9275f2b : Rule (edge c6bb08b99ebfcf4cf) :=
  labelled_rule c6bb08b99ebfcf4cf c333a878e83ea8d96 cc7956937380d8bb7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c45e9d65fcaf2ca6b) (by decide) (by decide)

def cd7bfd15d322a9715 : Rule (edge c4a4f83caaf5b1981) :=
  labelled_rule c4a4f83caaf5b1981 c4038fb9b25c265fd cc7956937380d8bb7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @c45e9d65fcaf2ca6b) (by decide) (by decide)

theorem c20feaf7bd8f0fd2d : Universal (edge c2cf386300f1f7b90) 8 :=
  LeafCertificates.relabel c2cf386300f1f7b90 c799c2a9c2039b151 ([0, 2, 3, 4, 5, 1]).get false (by decide) (by decide) (by exact @cb2d8d0798cef3c69) (by decide)

def c3b2d87c85840e4ca : Rule (edge c0a4d70643ea5905f) :=
  labelled_rule c0a4d70643ea5905f cde3d68767b84b76b c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3)]).get
    11 4 (by exact @cf95e7ec2306fa589) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cf853a948fecec236 : Universal (edge cfc969e3d14e5434b) 12 :=
  LeafCertificates.relabel cfc969e3d14e5434b cd157e67521088db0 ([1, 2, 0, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @c290158457b2b71a5) (by decide)

def c3587c10b89f93499 : Rule (edge c07cf9900e1ed6da6) :=
  labelled_rule c07cf9900e1ed6da6 cde3d68767b84b76b c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @cf95e7ec2306fa589) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c49ffe554fced5e11 : Rule (edge cc982dcc94861b84f) :=
  labelled_rule cc982dcc94861b84f c39922b1b82fd3bdd cbb856ac26571f076 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c6642b189836d50d0) (by decide) (by decide)

def c82035cc3e5421c6d : Rule (edge c3c3ae30fb5e05115) :=
  labelled_rule c3c3ae30fb5e05115 c506505ea77394bb5 cbb856ac26571f076 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c6642b189836d50d0) (by decide) (by decide)

def cbf01fb30ec65fabb : Rule (edge cae5452d5cd94775e) :=
  labelled_rule cae5452d5cd94775e c7cc7db55cbb36325 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @c52ef71569d6aa936) (by exact @c23283b870e88006f) (by decide) (by decide)

def c5abd1fdad153c4b2 : Rule (edge c8063bc531bad3d79) :=
  labelled_rule c8063bc531bad3d79 c333a878e83ea8d96 ca370b3a1245b30b9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c0320c3cc2f17e56c) (by decide) (by decide)

def c67b1c188e945df63 : Rule (edge c2732ee2ddbb536d9) :=
  labelled_rule c2732ee2ddbb536d9 c7cc7db55cbb36325 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3)]).get
    10 4 (by exact @c52ef71569d6aa936) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cf5aab52fc8462267 : Universal (edge c288f7be58b8dfcaf) 11 :=
  combine_pieces c288f7be58b8dfcaf cde3d68767b84b76b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    11 1 (by exact @cf95e7ec2306fa589) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c892b010dc8bf589a : Rule (edge c623e142232f066d9) :=
  labelled_rule c623e142232f066d9 c506505ea77394bb5 c5eba1c969370e1bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def cab5506260b194673 : Rule (edge ce084beddfcdb0177) :=
  labelled_rule ce084beddfcdb0177 c4038fb9b25c265fd c75a2668947f1a0ea ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c36f2e1e91964af3f) (by decide) (by decide)

def c03157c218b4ea77d : Rule (edge cffe79cc3280c9bb9) :=
  labelled_rule cffe79cc3280c9bb9 c6908af8c87dfe9b6 c5eba1c969370e1bb ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def c404229a39b80a32e : Rule (edge c20dfc14f4078e25b) :=
  labelled_rule c20dfc14f4078e25b c3e2c7fa60d5aaeb4 c5eba1c969370e1bb ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def ce65d0d4b911ffbc8 : Rule (edge c5da7fee669db5ccc) :=
  labelled_rule c5da7fee669db5ccc ce9a9fe1773e586bb c5eba1c969370e1bb ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def c6c00ee0c46eaeb8f : Rule (edge c2448941b4c789d73) :=
  labelled_rule c2448941b4c789d73 c21d6b4b6e2e72874 c5eba1c969370e1bb ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def c71dcfbf57d1ae416 : Rule (edge ca57ea07b358367a9) :=
  labelled_rule ca57ea07b358367a9 c7f26bb9220e70106 c5eba1c969370e1bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

theorem c09310f6bf11ecd2d : Universal (edge ced8b6f0a975aa3c4) 16 :=
  LeafCertificates.relabel ced8b6f0a975aa3c4 c4b82669a23e3959d ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @ccbb2f9e87b254db7) (by decide)

def c6e46d9b87477b7a6 : Rule (edge c82bd91087f495efc) :=
  labelled_rule c82bd91087f495efc c4038fb9b25c265fd c5459bbb4b33b7788 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c12189c0912f52bf3) (by decide) (by decide)

theorem c4adfdcfcfacaa7f8 : Universal (edge c69b54ac313336a0f) 17 :=
  LeafCertificates.relabel c69b54ac313336a0f c531d34c058351c05 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @c90437bb6ea41af9d) (by decide)

def cd7ed1099b60eaf63 : Rule (edge c6c325a96f8820557) :=
  labelled_rule c6c325a96f8820557 c7517c4eb6b9365ab c5eba1c969370e1bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def c3d4ca822c787715d : Rule (edge c287ffb62d3d7102b) :=
  labelled_rule c287ffb62d3d7102b cab09b8411fb99fe2 c5eba1c969370e1bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @c7c6dab6fdfe633d1) (by decide) (by decide)

def cdf96de0040cd06b4 : Rule (edge c4bbd57626deef569) :=
  labelled_rule c4bbd57626deef569 c506505ea77394bb5 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def cc0bfe4160dbba0f0 : Rule (edge c5e800b8e84af5214) :=
  labelled_rule c5e800b8e84af5214 c6908af8c87dfe9b6 cd613f4a70a0b5d2c ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def cf1224d561df11f79 : Rule (edge cd17915fa16b03b6b) :=
  labelled_rule cd17915fa16b03b6b c3e2c7fa60d5aaeb4 cd613f4a70a0b5d2c ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c27f1178be0d2a9e3 : Rule (edge cf0e75d3b04a014ea) :=
  labelled_rule cf0e75d3b04a014ea ce9a9fe1773e586bb cd613f4a70a0b5d2c ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c14bb468b84a61011 : Rule (edge cf395a02542d3cc14) :=
  labelled_rule cf395a02542d3cc14 c21d6b4b6e2e72874 cd613f4a70a0b5d2c ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c3b01dc4d56b98f63 : Rule (edge c40dbfe4119d8161c) :=
  labelled_rule c40dbfe4119d8161c c66fe8c4eedcf99b7 cd613f4a70a0b5d2c ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c938b9a2198c3624d : Rule (edge c29b658346de6f486) :=
  labelled_rule c29b658346de6f486 c7fad7dbefe3c57fe cd613f4a70a0b5d2c ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c6c05f67e9ef108fe : Rule (edge c517a599fdc8655bc) :=
  labelled_rule c517a599fdc8655bc c39922b1b82fd3bdd cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c96aefb4f4e5a2570 : Rule (edge c5c1af4b28eb2ff17) :=
  labelled_rule c5c1af4b28eb2ff17 c39922b1b82fd3bdd ce54c1f5dd28ee73f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @ce2f3e0ab878be97a) (by decide) (by decide)

theorem c53f75b124c77fc20 : Universal (edge c5cbb60c012c45557) 11 :=
  LeafCertificates.relabel c5cbb60c012c45557 c6f255d8c9027dbed ([1, 4, 5, 6, 7, 2, 3, 0]).get false (by decide) (by decide) (by exact @c05f3578ca71361f4) (by decide)

def ca29c1246ba792810 : Rule (edge c20f072de787c2294) :=
  labelled_rule c20f072de787c2294 c318e866e782d32cc cacd5d44d386cd7a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @c27a10c0e969eb839) (by decide) (by decide)

theorem c36c5dda63cd688be : Universal (edge c07aee91e0f7fb0c0) 15 :=
  LeafCertificates.relabel c07aee91e0f7fb0c0 c44b60ebbb807fc8a ([2, 1, 0, 7, 8, 9, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @c8a0f81756cc5a5d6) (by decide)

def cc80f554618cc6eae : Rule (edge c2dad10acde00b17a) :=
  labelled_rule c2dad10acde00b17a c7f26bb9220e70106 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c48bf04ffbd3fb97f : Rule (edge ccbda3c574545fe03) :=
  labelled_rule ccbda3c574545fe03 c7f26bb9220e70106 ce54c1f5dd28ee73f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @ce2f3e0ab878be97a) (by decide) (by decide)

theorem cad7933e68a83accc : Universal (edge c81fb5abea2043a3b) 20 :=
  combine_pieces c81fb5abea2043a3b cd2e9b6fb3d092c68 c27f045482b4c24b2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 9 (by exact @c45dcbb1cc76125d4) (by exact @c76806c73759d4979) (by decide) (by decide)

def c1cad8efe12b8138a : Rule (edge c938b42613d0b3e3c) :=
  labelled_rule c938b42613d0b3e3c c7517c4eb6b9365ab cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def cea64f174b7e98d25 : Rule (edge c4a5ee263803eaa85) :=
  labelled_rule c4a5ee263803eaa85 c69d8d0d152c89ee5 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c19b62bdf9b480872 : Rule (edge c97ce8be2ae4814f6) :=
  labelled_rule c97ce8be2ae4814f6 c014a5221047c15a2 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c7b1d3d0276b65fa5 : Rule (edge c9429696ed410b160) :=
  labelled_rule c9429696ed410b160 cab09b8411fb99fe2 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c1404f5754a788774 : Rule (edge cff8ca4afecac4125) :=
  labelled_rule cff8ca4afecac4125 ca282e1e1c9e3dbd2 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 13 (by exact @cc5ecbedd8b054a9b) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def cafbf5742d642872d : Rule (edge c9b88f5161830d043) :=
  labelled_rule c9b88f5161830d043 c7ee418bb889beef0 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @cb03968306f208b9c) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c5ba7e1e76cf80d0c : Rule (edge cc0eb7aad69b02f89) :=
  labelled_rule cc0eb7aad69b02f89 c52f71ffa3a6dcd08 cd613f4a70a0b5d2c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 13 (by exact @cbfca1ddaeeb0cd98) (by exact @cb1f4fc6019e292e5) (by decide) (by decide)

def c2dcabcce3a8514c3 : Rule (edge ca8a6e20cab307acf) :=
  labelled_rule ca8a6e20cab307acf c4a7f4c7bc8e22e80 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c03103f2350a3979b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbcc416f082907f27 : Rule (edge cb4dd1d5e4cd28a05) :=
  labelled_rule cb4dd1d5e4cd28a05 c2ab32232faba5a59 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c40fb4e36c3122944) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cef412164c73c93df : PortOrder.Rule (edge cc63ddac19f5e345f) :=
  PortOrder.labelled cc63ddac19f5e345f (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc63ddac19f5e345f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfa6fdfdebdfd53b8 : PortOrder.Rule (edge cfd7a363fcd460393) :=
  PortOrder.labelled cfd7a363fcd460393 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfd7a363fcd460393.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7f34b15c97239ece c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13b9beb87bffdd68 : PortOrder.Rule (edge c0ef60c96a8d89a5b) :=
  PortOrder.labelled c0ef60c96a8d89a5b (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0ef60c96a8d89a5b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7f34b15c97239ece c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceebc8bd715718c30 : PortOrder.Rule (edge c3409b14c308da789) :=
  PortOrder.labelled c3409b14c308da789 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3409b14c308da789.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c7f34b15c97239ece c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c431077aa9f9326e0 : PortOrder.Rule (edge cc675256f254b3068) :=
  PortOrder.labelled cc675256f254b3068 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc675256f254b3068.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c7f34b15c97239ece c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c909195aaa0bb27e9 : PortOrder.Rule (edge c55f0dae3417376b4) :=
  PortOrder.labelled c55f0dae3417376b4 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c55f0dae3417376b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c7f34b15c97239ece c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c40200ffd1dfa0bb7 : PortOrder.Rule (edge c7fd229d586fe89d9) :=
  PortOrder.labelled c7fd229d586fe89d9 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7fd229d586fe89d9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c7f34b15c97239ece c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf5ed40f1dc0062e7 : PortOrder.Rule (edge c16b5a1cefed35603) :=
  PortOrder.labelled c16b5a1cefed35603 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c7f34b15c97239ece c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16b5a1cefed35603.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c7f34b15c97239ece c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb5055d4b682f3557 : PortOrder.Rule (edge c68d329514013e093) :=
  PortOrder.labelled c68d329514013e093 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c33600490b647b635 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c68d329514013e093.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c33600490b647b635 e.1) (c33600490b647b635 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfc6856f510234a9d : PortOrder.Rule (edge c68d329514013e093) :=
  PortOrder.labelled c68d329514013e093 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cdb9a5ca8236c2d51 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c68d329514013e093.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (cdb9a5ca8236c2d51 e.1) (cdb9a5ca8236c2d51 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4c5a0675e4f8d580 : PortOrder.Rule (edge c2369012c74a2687c) :=
  PortOrder.labelled c2369012c74a2687c (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfe85379fcf667e4d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cfe85379fcf667e4d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf7aecec8859e150a) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2369012c74a2687c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfe85379fcf667e4d c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0154e55d6490f7a4 : PortOrder.Rule (edge c2369012c74a2687c) :=
  PortOrder.labelled c2369012c74a2687c (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cccb5eb4294a1c067 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2369012c74a2687c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (cccb5eb4294a1c067 e.1) (cccb5eb4294a1c067 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4a63fb369f28d173 : PortOrder.Rule (edge c0fa10166b4756d80) :=
  PortOrder.labelled c0fa10166b4756d80 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc654af77302828b4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc654af77302828b4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5467e081bb243159) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0fa10166b4756d80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc654af77302828b4 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc3d2ed5fb0d2253c : PortOrder.Rule (edge c0fa10166b4756d80) :=
  PortOrder.labelled c0fa10166b4756d80 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    ce52322b47781253f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0fa10166b4756d80.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (ce52322b47781253f e.1) (ce52322b47781253f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc3c4e35d716efae1 : PortOrder.Rule (edge c8aff90cb9561b12a) :=
  PortOrder.labelled c8aff90cb9561b12a (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4124cac1424e20ca c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4124cac1424e20ca c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3f9df3f2535f01bb) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8aff90cb9561b12a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4124cac1424e20ca c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7f2d4451141f427a : PortOrder.Rule (edge c8aff90cb9561b12a) :=
  PortOrder.labelled c8aff90cb9561b12a (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c215c755a4ada0de2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8aff90cb9561b12a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (c215c755a4ada0de2 e.1) (c215c755a4ada0de2 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2c0736bc13f3e7e4 : PortOrder.Rule (edge c7e6f6fa0781e64f7) :=
  PortOrder.labelled c7e6f6fa0781e64f7 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1c4716eb2448a8d0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c1c4716eb2448a8d0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6bf50215c3915e16) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e6f6fa0781e64f7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1c4716eb2448a8d0 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca7a7d1d5bef72040 : PortOrder.Rule (edge c7e6f6fa0781e64f7) :=
  PortOrder.labelled c7e6f6fa0781e64f7 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    ccb0c0e21c8a82774 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e6f6fa0781e64f7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (ccb0c0e21c8a82774 e.1) (ccb0c0e21c8a82774 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c0c2e13f77dd87a27 : Universal (edge c84d16a943d1b49b3) 17 :=
  LeafCertificates.relabel c84d16a943d1b49b3 c7f13429e1eb0beed ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c0659eced263881d7) (by decide)

noncomputable def c2ba600ad260da57c : PortOrder.Rule (edge cd439f3a7961c5219) :=
  PortOrder.labelled cd439f3a7961c5219 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cb2d0dd2a24211c0e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd439f3a7961c5219.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (cb2d0dd2a24211c0e e.1) (cb2d0dd2a24211c0e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce563c6fb1fc0955d : PortOrder.Rule (edge c9e1bc6d81313b58c) :=
  PortOrder.labelled c9e1bc6d81313b58c (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cc80f1958b23cfdf7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9e1bc6d81313b58c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c7f34b15c97239ece c506505ea77394bb5) p)) (cc80f1958b23cfdf7 e.1) (cc80f1958b23cfdf7 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf884fd646ccac3d3 : PortOrder.Rule (edge c3fac20cd2857da25) :=
  PortOrder.labelled c3fac20cd2857da25 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c95d591c716723d43 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c95d591c716723d43 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7e4959d69d49e4d9) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3fac20cd2857da25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c95d591c716723d43 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdceff1e09ff49d76 : PortOrder.Rule (edge c3fac20cd2857da25) :=
  PortOrder.labelled c3fac20cd2857da25 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3fac20cd2857da25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2d50666ba5b062ee : PortOrder.Rule (edge c9001163b65554bcd) :=
  PortOrder.labelled c9001163b65554bcd (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c75ee294604e8dda8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c75ee294604e8dda8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf97e9f77d572c2dd) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9001163b65554bcd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c75ee294604e8dda8 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c20895f7139a6322a : PortOrder.Rule (edge c9001163b65554bcd) :=
  PortOrder.labelled c9001163b65554bcd (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9001163b65554bcd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1a0159a6df83c650 : PortOrder.Rule (edge c996b63a83f7b5bd8) :=
  PortOrder.labelled c996b63a83f7b5bd8 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce90994f52b05b79c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce90994f52b05b79c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd34a2a785482f104) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c996b63a83f7b5bd8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce90994f52b05b79c c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd3ab5534fad7fcfc : PortOrder.Rule (edge c996b63a83f7b5bd8) :=
  PortOrder.labelled c996b63a83f7b5bd8 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c996b63a83f7b5bd8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c32357c4e852d2cec : PortOrder.Rule (edge c7f93f00cedcd28b7) :=
  PortOrder.labelled c7f93f00cedcd28b7 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc10c373451086af7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc10c373451086af7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2476b46c62ad7d95) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f93f00cedcd28b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc10c373451086af7 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cefd106410ce967c4 : PortOrder.Rule (edge c7f93f00cedcd28b7) :=
  PortOrder.labelled c7f93f00cedcd28b7 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f93f00cedcd28b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1ba4745db05a2478 : PortOrder.Rule (edge c56d12f4b9f7cd798) :=
  PortOrder.labelled c56d12f4b9f7cd798 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56d12f4b9f7cd798.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c7f34b15c97239ece c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfaa1fcb5231828a2 : PortOrder.Rule (edge c3e937d917ac043d6) :=
  PortOrder.labelled c3e937d917ac043d6 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2d76a2c137cb4916 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2d76a2c137cb4916 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9b9f2509dd1ecccb) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3e937d917ac043d6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2d76a2c137cb4916 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0371851df258cbd0 : PortOrder.Rule (edge c3e937d917ac043d6) :=
  PortOrder.labelled c3e937d917ac043d6 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3e937d917ac043d6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c821ae8235ff0158d : PortOrder.Rule (edge cf180eb7177dc20cb) :=
  PortOrder.labelled cf180eb7177dc20cb (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd66908d785c485a2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd66908d785c485a2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7816a22f9c847f6c) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf180eb7177dc20cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd66908d785c485a2 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf609f664e76c76eb : PortOrder.Rule (edge cf180eb7177dc20cb) :=
  PortOrder.labelled cf180eb7177dc20cb (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf180eb7177dc20cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c21b9e67bea513eed : PortOrder.Rule (edge c7b84f2e014d6f55d) :=
  PortOrder.labelled c7b84f2e014d6f55d (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c19bd9db663c134d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c19bd9db663c134d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c75c415f9a17efd10) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7b84f2e014d6f55d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c19bd9db663c134d3 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf43eff2df8f71b9b : PortOrder.Rule (edge c7b84f2e014d6f55d) :=
  PortOrder.labelled c7b84f2e014d6f55d (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7b84f2e014d6f55d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c7f34b15c97239ece c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c45a8500875a5ad03 : PortOrder.Rule (edge cb369e11fd8a0f5a8) :=
  PortOrder.labelled cb369e11fd8a0f5a8 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce23f03d8867ff812 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce23f03d8867ff812 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd56a6eec83cbb067) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb369e11fd8a0f5a8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce23f03d8867ff812 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4ad644c6313475ca : PortOrder.Rule (edge cb369e11fd8a0f5a8) :=
  PortOrder.labelled cb369e11fd8a0f5a8 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c7f34b15c97239ece c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c7f34b15c97239ece c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @ca7d81a42c02e9d79) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb369e11fd8a0f5a8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c7f34b15c97239ece c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c9eaa1bd47e05f670 : Rule (edge cce8cfb9e2c3ceaea) :=
  labelled_rule cce8cfb9e2c3ceaea c60e44bba6ee6a85f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c18275f04bc044a10 : Universal (edge c3b7b727d7cd829d5) 13 :=
  combine_pieces c3b7b727d7cd829d5 c9f1879454bdb92f5 c333a878e83ea8d96 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @c4b195888819b8386) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc4405fd2972e1f6f : Rule (edge ca9212ec2408238fe) :=
  labelled_rule ca9212ec2408238fe c2d0551c1c72e7208 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c561862666099ad54) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c999072d2598e1c93 : Rule (edge c16d6a54d0dd659f0) :=
  labelled_rule c16d6a54d0dd659f0 cb48075019d852b0f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c54fe8d19beccc037) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c07e8002ce72254ae : PortOrder.Rule (edge c5c6da2d2ad64a8dc) :=
  PortOrder.labelled c5c6da2d2ad64a8dc (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5c6da2d2ad64a8dc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7a6ffbe1007166b5 : PortOrder.Rule (edge c3e7350b868ce0530) :=
  PortOrder.labelled c3e7350b868ce0530 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3e7350b868ce0530.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c32bd464e7331826c : PortOrder.Rule (edge ca8307cea17aa0d38) :=
  PortOrder.labelled ca8307cea17aa0d38 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8307cea17aa0d38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c60e44bba6ee6a85f c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c90267d13eb8867bb : PortOrder.Rule (edge c9fd8e17ee1379de7) :=
  PortOrder.labelled c9fd8e17ee1379de7 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9fd8e17ee1379de7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c60e44bba6ee6a85f c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb6125f89369bcbf2 : PortOrder.Rule (edge c4402bd36af7b8602) :=
  PortOrder.labelled c4402bd36af7b8602 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4402bd36af7b8602.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1cd12152034349a1 : PortOrder.Rule (edge c8dd9a8638da9f3f5) :=
  PortOrder.labelled c8dd9a8638da9f3f5 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8dd9a8638da9f3f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c60e44bba6ee6a85f c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbc3f86421eeaab8b : PortOrder.Rule (edge c0d28f1e893401cdf) :=
  PortOrder.labelled c0d28f1e893401cdf (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0d28f1e893401cdf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c60e44bba6ee6a85f c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c805d539fcabdb670 : PortOrder.Rule (edge ce8be5f7fffb06ba2) :=
  PortOrder.labelled ce8be5f7fffb06ba2 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c33600490b647b635 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8be5f7fffb06ba2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c33600490b647b635 e.1) (c33600490b647b635 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c03486b549432476a : PortOrder.Rule (edge ce8be5f7fffb06ba2) :=
  PortOrder.labelled ce8be5f7fffb06ba2 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cdb9a5ca8236c2d51 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8be5f7fffb06ba2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) p)) (cdb9a5ca8236c2d51 e.1) (cdb9a5ca8236c2d51 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9d6c529874161ce7 : PortOrder.Rule (edge ca2110e15886cda13) :=
  PortOrder.labelled ca2110e15886cda13 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2adc46a2d8a7d038 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2adc46a2d8a7d038 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce52569a0168ae584) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2110e15886cda13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2adc46a2d8a7d038 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6ad638b861d4ba32 : PortOrder.Rule (edge ca2110e15886cda13) :=
  PortOrder.labelled ca2110e15886cda13 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cccb5eb4294a1c067 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2110e15886cda13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) p)) (cccb5eb4294a1c067 e.1) (cccb5eb4294a1c067 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6a197d7c2bbcb8c7 : PortOrder.Rule (edge c527c793984c9d777) :=
  PortOrder.labelled c527c793984c9d777 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce34250ba25b81b6a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce34250ba25b81b6a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9da014102c16b976) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c527c793984c9d777.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce34250ba25b81b6a c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cee19306a9ef1cae5 : PortOrder.Rule (edge c527c793984c9d777) :=
  PortOrder.labelled c527c793984c9d777 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    ce52322b47781253f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c527c793984c9d777.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) p)) (ce52322b47781253f e.1) (ce52322b47781253f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c64f483c1b1857665 : PortOrder.Rule (edge c28025ac1b659dcc3) :=
  PortOrder.labelled c28025ac1b659dcc3 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3162064dfe77cdac c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3162064dfe77cdac c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c386ae4445ed53480) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c28025ac1b659dcc3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3162064dfe77cdac c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c710ae167ff409727 : PortOrder.Rule (edge c28025ac1b659dcc3) :=
  PortOrder.labelled c28025ac1b659dcc3 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c215c755a4ada0de2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c28025ac1b659dcc3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c215c755a4ada0de2 e.1) (c215c755a4ada0de2 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7fe9d00dd0db57af : PortOrder.Rule (edge c26f5f9027a40fe23) :=
  PortOrder.labelled c26f5f9027a40fe23 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce3d7e8304cc0af8f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce3d7e8304cc0af8f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cefbe151194c7928f) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c26f5f9027a40fe23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce3d7e8304cc0af8f c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce6285bdfe160d624 : PortOrder.Rule (edge c26f5f9027a40fe23) :=
  PortOrder.labelled c26f5f9027a40fe23 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    ccb0c0e21c8a82774 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c26f5f9027a40fe23.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) p)) (ccb0c0e21c8a82774 e.1) (ccb0c0e21c8a82774 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c71d6e09d85425a8a : Universal (edge c0795868c7762a7da) 17 :=
  LeafCertificates.relabel c0795868c7762a7da c179ec7498f40ba15 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c2a0b4ad7b78135ad) (by decide)

noncomputable def cf2433ba3bb086c34 : PortOrder.Rule (edge c5cb93853a4ca0c11) :=
  PortOrder.labelled c5cb93853a4ca0c11 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cb2d0dd2a24211c0e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5cb93853a4ca0c11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c60e44bba6ee6a85f c506505ea77394bb5) p)) (cb2d0dd2a24211c0e e.1) (cb2d0dd2a24211c0e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8d422635c8d03711 : PortOrder.Rule (edge c3c5ea9550dbf23f4) :=
  PortOrder.labelled c3c5ea9550dbf23f4 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb891961f4d76dd7e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb891961f4d76dd7e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c99175f743f53ccb8) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c5ea9550dbf23f4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb891961f4d76dd7e c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced9ab245f7374464 : PortOrder.Rule (edge c3c5ea9550dbf23f4) :=
  PortOrder.labelled c3c5ea9550dbf23f4 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c5ea9550dbf23f4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2f782276872830d1 : PortOrder.Rule (edge cac8d3a0c532c50e0) :=
  PortOrder.labelled cac8d3a0c532c50e0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c46ed7fe6c53eb5d9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c46ed7fe6c53eb5d9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c48bd5e61bd81441d) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac8d3a0c532c50e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c46ed7fe6c53eb5d9 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2e1db311fc5f71fb : PortOrder.Rule (edge cac8d3a0c532c50e0) :=
  PortOrder.labelled cac8d3a0c532c50e0 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac8d3a0c532c50e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd2cb4fb540dc853e : PortOrder.Rule (edge c111265d0030e61ba) :=
  PortOrder.labelled c111265d0030e61ba (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3914d40389fe58ea c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3914d40389fe58ea c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c979f0a3b423ccfac) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c111265d0030e61ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3914d40389fe58ea c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdd1baa7607cb10f1 : PortOrder.Rule (edge c111265d0030e61ba) :=
  PortOrder.labelled c111265d0030e61ba (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c111265d0030e61ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca1df8421f4b937ba : PortOrder.Rule (edge c1d6bc48f76a5b242) :=
  PortOrder.labelled c1d6bc48f76a5b242 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c38dfff33f767f6bb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c38dfff33f767f6bb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc06b1e234c203f52) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1d6bc48f76a5b242.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c38dfff33f767f6bb c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c258efd2212af6a39 : PortOrder.Rule (edge c1d6bc48f76a5b242) :=
  PortOrder.labelled c1d6bc48f76a5b242 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1d6bc48f76a5b242.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c60e44bba6ee6a85f c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8af2ada0ffbe54ac : PortOrder.Rule (edge c8e12e1415114bdf2) :=
  PortOrder.labelled c8e12e1415114bdf2 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83b8a6e26ee37cae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c83b8a6e26ee37cae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd252daef4371b94f) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8e12e1415114bdf2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83b8a6e26ee37cae c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c749b843aa9acdf76 : PortOrder.Rule (edge c8e12e1415114bdf2) :=
  PortOrder.labelled c8e12e1415114bdf2 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8e12e1415114bdf2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c87681f3d844c0de4 : PortOrder.Rule (edge c8488e82867282068) :=
  PortOrder.labelled c8488e82867282068 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc2bfca1269a2b164 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc2bfca1269a2b164 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cdd7361f7c1d83f4d) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8488e82867282068.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc2bfca1269a2b164 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6d197d6c4ca45f70 : PortOrder.Rule (edge c8488e82867282068) :=
  PortOrder.labelled c8488e82867282068 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c091d21cd4d1e03cf) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8488e82867282068.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c60e44bba6ee6a85f c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ca58790c046455ed6 : Rule (edge c4d4e49288a009e13) :=
  labelled_rule c4d4e49288a009e13 c25a231d47d9f7c55 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c28ffc400cb6ecb5f : Universal (edge c548fd1557568ee81) 12 :=
  combine_pieces c548fd1557568ee81 cd6549060a0192647 c333a878e83ea8d96 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @ca31f54ecd36a256c) (by exact @c23283b870e88006f) (by decide) (by decide)

def c4e1db65d4164fd30 : Rule (edge c55a8ac3e0118c94b) :=
  labelled_rule c55a8ac3e0118c94b cdafdd16af510b12f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cf59e01893e6f5a34) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3c86a3ab4ff82968 : Rule (edge cc21350d98631b6bc) :=
  labelled_rule cc21350d98631b6bc c884657fcf25d633a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c06f12ee3b779e007) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c10fda0aa76f22a6b : PortOrder.Rule (edge c82d78c6da91e6013) :=
  PortOrder.labelled c82d78c6da91e6013 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c82d78c6da91e6013.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c25a231d47d9f7c55 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

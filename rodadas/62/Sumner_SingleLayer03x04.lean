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
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def c972546d87bcfab2a : PortOrder.Rule (edge ca2ef3ebc1e74bbdb) :=
  PortOrder.labelled ca2ef3ebc1e74bbdb (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c8f637b454dfed535 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c8f637b454dfed535 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @cf073d6d3f321b2bf) (by exact @c7227043c9b76d235))
    c288581935db1d1ff (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2ef3ebc1e74bbdb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c8f637b454dfed535 c506505ea77394bb5) p)) (c288581935db1d1ff e.1) (c288581935db1d1ff e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd639604a44781287 : PortOrder.Rule (edge ca6460abbde872ff6) :=
  PortOrder.labelled ca6460abbde872ff6 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ca416c2298bfbb0bf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 ca416c2298bfbb0bf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @cf857333a45a37a93) (by exact @c7227043c9b76d235))
    c6767970fe5731ad8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca6460abbde872ff6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ca416c2298bfbb0bf c506505ea77394bb5) p)) (c6767970fe5731ad8 e.1) (c6767970fe5731ad8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c419f05139dd82b20 : Universal (edge cd85ffc12312adc97) 15 :=
  combine_pieces cd85ffc12312adc97 c93b14bb413803bef cdc11cbfe32f5d516 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca8cc91cba6c44042) (by exact @cfad4b4f154018f3f) (by decide) (by decide)

def cbad0db324c0500c4 : Rule (edge c9cdd84ee7e7a0f6c) :=
  labelled_rule c9cdd84ee7e7a0f6c c506505ea77394bb5 cbd2c0f7221fad71c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cf93bde5399cc4ded) (by decide) (by decide)

theorem c8a25717cdad9f157 : Universal (edge cf62085cb20f99b0f) 10 :=
  by_window ([cc366855d0a9678ec, c62520381020fb2bf] : List (Rule (edge cf62085cb20f99b0f))).get 10 4 0 (by decide) (by decide)

theorem c2a9fdd8c29476746 : Universal (edge c3c222706d23b9d13) 13 :=
  ScoreSeed.by_scores ([ce51dc02fd276a9d3, c6a6176059084cfb1] : List (Rule (edge c3c222706d23b9d13))).get 13 6 6 (by decide) c9b27e7acd8431906

def caf9681db5c701fc1 : Rule (edge c8986322f56e6a9f2) :=
  labelled_rule c8986322f56e6a9f2 c506505ea77394bb5 ca4cb214bf5a04716 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c73c9c451d07682ae) (by decide) (by decide)

def c3d4d267405a3ce02 : Rule (edge c24c4f136c06cf3dc) :=
  labelled_rule c24c4f136c06cf3dc ca56a7e4a768ce7e5 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c0bcd09221174ffc0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c766c0232004c6457 : Universal (edge cc5ce87bc4846afc8) 11 :=
  LeafCertificates.relabel cc5ce87bc4846afc8 cf9ec29f99013da9b ([1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c19c39374f5a4379c) (by decide)

def ce6e6fb9924e870eb : Rule (edge c93f309edc2b23d20) :=
  labelled_rule c93f309edc2b23d20 cae3fa038fad85515 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @c085796662556d128) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9873b843ce81b6e9 : Rule (edge c3a4e254d3a4bdfe0) :=
  labelled_rule c3a4e254d3a4bdfe0 c5b0f516b2a10b20d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c73703438da38d1b5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c03a9734cda304ee3 : Rule (edge c87aaa64551350fce) :=
  labelled_rule c87aaa64551350fce c3848f68961143033 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c0455f08d3e27ac58) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ccab69e5d8968953d : PortOrder.Rule (edge c87aaa64551350fce) :=
  PortOrder.labelled c87aaa64551350fce (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 ca94c53015539b57a c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 ca94c53015539b57a c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c4fda4138b6609e31) (by exact @c7227043c9b76d235))
    ca6e00cfb310412c4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c87aaa64551350fce.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 ca94c53015539b57a c506505ea77394bb5) p)) (ca6e00cfb310412c4 e.1) (ca6e00cfb310412c4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cd3e1092e2f50c71c : Rule (edge cb134948ad7c4141a) :=
  labelled_rule cb134948ad7c4141a ce2f7e885bb9b4c8f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c48df1a6dfd073abf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd67e79c116c3c10e : Rule (edge c67c2f43a46cf5d7e) :=
  labelled_rule c67c2f43a46cf5d7e ceb3b4032fd649368 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @cad81c993abf0e38d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c09304be47c3fda96 : Rule (edge cc1e67d29c695a11b) :=
  labelled_rule cc1e67d29c695a11b cc41115d31640a09c c747456c520e9f640 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c531d89ddfd732936) (by exact @c54c75381e4bd54bb) (by decide) (by decide)

theorem cbe4fc03f292d2172 : Universal (edge c8b12616b42e581fe) 13 :=
  by_window ([cc26250f6976fe065, c546a686b9216b1a1] : List (Rule (edge c8b12616b42e581fe))).get 13 3 4 (by decide) (by decide)

def ce69dacf87e70d70f : Rule (edge c8eb7011e6bb31e66) :=
  labelled_rule c8eb7011e6bb31e66 c4038fb9b25c265fd ceffb5f764ef9e56f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c45cc1cbc7225561e) (by decide) (by decide)

def c1fbebf9a8e60b851 : Rule (edge c94b82ceaf57d1433) :=
  labelled_rule c94b82ceaf57d1433 ce6da8f8431d9b387 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @cc9cd5a1f55718e4f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cde75cf46af829834 : Rule (edge cbc1048bd6cd0b52b) :=
  labelled_rule cbc1048bd6cd0b52b c23c160a343dda29e ceffb5f764ef9e56f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c45cc1cbc7225561e) (by decide) (by decide)

def cfcb67bd87bc38c5f : Rule (edge cf5511ce25870c9d8) :=
  labelled_rule cf5511ce25870c9d8 cbfa6c885bbf89462 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c4bc857008ccf08fe) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c51235d78bd43c281 : Universal (edge c56564ef2388858fc) 20 :=
  combine_pieces c56564ef2388858fc c93b14bb413803bef cb4f21d04a25d75df ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @ca8cc91cba6c44042) (by exact @cd983ae90e18fb8fc) (by decide) (by decide)

def ca3d3c2204105264c : Rule (edge c4398c0d5ae821fc6) :=
  labelled_rule c4398c0d5ae821fc6 c333a878e83ea8d96 c2c28c1864e1f404d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c34d20d2c5e3fb70a) (by decide) (by decide)

def ccb76e98d132ff074 : Rule (edge cbd2d4712b9cbdd86) :=
  labelled_rule cbd2d4712b9cbdd86 c506505ea77394bb5 c107b0d3a90557a1f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c1781d0218247cd62) (by decide) (by decide)

def c5b06c5a2743e7b11 : Rule (edge c612794870c457478) :=
  labelled_rule c612794870c457478 c506505ea77394bb5 c5fcbce0f07172657 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cd98386e726d94588) (by decide) (by decide)

def c40e5e7a71170bc99 : Rule (edge c8473d966dc74a768) :=
  labelled_rule c8473d966dc74a768 c506505ea77394bb5 c393aa79c0cb3d85d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cf9870b21a1a8a7bb) (by decide) (by decide)

def c9742c2e5903918dc : Rule (edge ce2e9ddfbe6033a42) :=
  labelled_rule ce2e9ddfbe6033a42 c120421dd9f2a9575 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cdb4639c7e047f854) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7da7725d8e1b7b69 : Universal (edge c41056e094091da24) 14 :=
  by_window ([cbe5aefaeb79314c8, c671d02d057c9dfa1, cf068a231f95839aa] : List (Rule (edge c41056e094091da24))).get 14 4 0 (by decide) (by decide)

theorem cebb97a9eb5e1b73f : Universal (edge cb8bf69b3b29d7392) 8 :=
  by_window ([c41b3840a6ad3bb9c, c885dc16cb16110e2] : List (Rule (edge cb8bf69b3b29d7392))).get 8 0 4 (by decide) (by decide)

def cd4d19266fea8e891 : Rule (edge c0af02ae11bbce23e) :=
  labelled_rule c0af02ae11bbce23e cb8429b4b24ad0d7e c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c28a5d3da4a689ac0) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ca0583b888e9018c7 : PortOrder.Rule (edge ca2f5f9415146475c) :=
  PortOrder.labelled ca2f5f9415146475c (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c17c38d94fe9eee6b c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c17c38d94fe9eee6b c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c71f120b9bf2ebcb6) (by exact @c7227043c9b76d235))
    ca4f314ad7a07f2b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2f5f9415146475c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c17c38d94fe9eee6b c506505ea77394bb5) p)) (ca4f314ad7a07f2b7 e.1) (ca4f314ad7a07f2b7 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3cf73662cda63daf : Universal (edge c1e0e8ac3d5b83c26) 17 :=
  combine_pieces c1e0e8ac3d5b83c26 cdc11cbfe32f5d516 c575ec6dce026652c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @cfad4b4f154018f3f) (by exact @c11d2cffe2bf4a2e5) (by decide) (by decide)

theorem c208348113cc9fa1c : Universal (edge c86252364db9ccdac) 12 :=
  by_window ([c6d096c058a547796, c47f66f037c9b406e] : List (Rule (edge c86252364db9ccdac))).get 12 6 0 (by decide) (by decide)

theorem c5d96a2a89450bf3d : Universal (edge cf552bf4618d582c2) 11 :=
  LeafCertificates.relabel cf552bf4618d582c2 cf12c4754a7b954f2 ([0, 1, 2, 3, 4, 5, 10, 8, 7, 6, 9]).get false (by decide) (by decide) (by exact @ccb7cf56496c3cafe) (by decide)

theorem c5a846fb797a26e48 : Universal (edge c6ba8c9ab6e1d4e33) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6ba8c9ab6e1d4e33))).get ([c9e2af172d511e232] : List (PortOrder.Rule (edge c6ba8c9ab6e1d4e33))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def c746788ddd080a551 : PortOrder.Rule (edge c75aec5f0167feba1) :=
  PortOrder.labelled c75aec5f0167feba1 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c13819a047b221c28 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c13819a047b221c28 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @ca5ecd6471b12721d) (by exact @c7227043c9b76d235))
    cf150335a12a936fe (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c75aec5f0167feba1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c13819a047b221c28 c506505ea77394bb5) p)) (cf150335a12a936fe e.1) (cf150335a12a936fe e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c599b65416a434a42 : PortOrder.Rule (edge c8bc6cb1cfa4e9750) :=
  PortOrder.labelled c8bc6cb1cfa4e9750 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c86c3bfcde81ea5ff c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c86c3bfcde81ea5ff c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cfddf5f682f020ba1) (by exact @c7227043c9b76d235))
    c4acb8be8b604bcf8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8bc6cb1cfa4e9750.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c86c3bfcde81ea5ff c506505ea77394bb5) p)) (c4acb8be8b604bcf8 e.1) (c4acb8be8b604bcf8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c775f3d74e412a95d : PortOrder.Rule (edge c328e5bee3c94bb1a) :=
  PortOrder.labelled c328e5bee3c94bb1a (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cc7f07ccc878a7ebe c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cc7f07ccc878a7ebe c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c467d53fc082273ea) (by exact @c7227043c9b76d235))
    c710eda5fca966be7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c328e5bee3c94bb1a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cc7f07ccc878a7ebe c506505ea77394bb5) p)) (c710eda5fca966be7 e.1) (c710eda5fca966be7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9f4caf265ff1c4c3 : PortOrder.Rule (edge cfefa6d4dfddce3d1) :=
  PortOrder.labelled cfefa6d4dfddce3d1 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cf3145ac20698ecf3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cf3145ac20698ecf3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c101b4cbd28b80562) (by exact @c7227043c9b76d235))
    c72a58bc9d7885aad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfefa6d4dfddce3d1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cf3145ac20698ecf3 c506505ea77394bb5) p)) (c72a58bc9d7885aad e.1) (c72a58bc9d7885aad e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca2c46760cc1d0fdf : PortOrder.Rule (edge c38ea988735662d51) :=
  PortOrder.labelled c38ea988735662d51 (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cdc667e37743f009c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cdc667e37743f009c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c3dba2d2faa9c986f) (by exact @c7227043c9b76d235))
    c38a721ad22694455 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c38ea988735662d51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cdc667e37743f009c c506505ea77394bb5) p)) (c38a721ad22694455 e.1) (c38a721ad22694455 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1d71afab3cd7e0be : Universal (edge c0c15897ad4fbbd03) 10 :=
  LeafCertificates.relabel c0c15897ad4fbbd03 c9a3e18b897c57fc3 ([0, 1, 2, 3, 4, 5, 8, 7, 6, 9]).get false (by decide) (by decide) (by exact @ca29329e6f78ec9de) (by decide)

theorem ce8f5725513b21ff8 : Universal (edge c3c2a04cb83e4f4f4) 12 :=
  LeafCertificates.relabel c3c2a04cb83e4f4f4 c95a32a9694627dfb ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @cac0b54d3f20160f2) (by decide)

theorem c5015a282f750a33a : Universal (edge c45050d489fe569a7) 13 :=
  LeafCertificates.relabel c45050d489fe569a7 c16b7c4dac961a95b ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c5dae3387ad8c0244) (by decide)

theorem cafde8e3c6cdaadaa : Universal (edge ca3c43020ab247655) 19 :=
  combine_pieces ca3c43020ab247655 c34c77c07615c167f caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 12 (by exact @c447d511931adee0e) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem c5ae655e97ecf0e36 : Universal (edge ce961be7d2843e85c) 20 :=
  combine_pieces ce961be7d2843e85c cf675fd5d727e7eac caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c84425effa82211d9) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem c7efdf3c6052b395b : Universal (edge ca55d83db8aee6631) 13 :=
  LeafCertificates.relabel ca55d83db8aee6631 c245dec2225de79ea ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c0997886808ad09a6) (by decide)

theorem c96126ab219fc40fb : Universal (edge cb677dccecb89d482) 19 :=
  combine_pieces cb677dccecb89d482 c76b95ea9798f1d77 caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 12 (by exact @caf504c8456b2e142) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem cd4359f22835c7f98 : Universal (edge c049c6d05d92628bb) 20 :=
  combine_pieces c049c6d05d92628bb c264b796e93e2a9b9 caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @ca138592ab17ef43e) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem cdb97ab7f3fd68392 : Universal (edge ce3ceb9594d425321) 19 :=
  combine_pieces ce3ceb9594d425321 c8751ee0c1ef07142 caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 12 (by exact @c88f2e7a342921fa6) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem c7d6a07c21d469a19 : Universal (edge cd511e1b586e44d30) 20 :=
  combine_pieces cd511e1b586e44d30 c4db1e45658ea882f caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c2080e6c5289906f0) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem cb1e4f78f89a11b42 : Universal (edge c0fd0a95490ba73c9) 20 :=
  combine_pieces c0fd0a95490ba73c9 cd9b3cbf431da6ec2 caf68843ac6f52c90 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c95fe70bc8ffdc513) (by exact @c062ab00711f014b5) (by decide) (by decide)

theorem c06dfe764525ed6ea : Universal (edge cd6c41a565f47e2b9) 11 :=
  LeafCertificates.relabel cd6c41a565f47e2b9 c1fac5cf12c5a8d92 ([1, 7, 6, 8, 9, 10, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @c03dd21a942bd0356) (by decide)

theorem cb532063e93d16ff6 : Universal (edge cb8475a4f67433bb9) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb8475a4f67433bb9))).get ([c279e87c11a1b7033] : List (PortOrder.Rule (edge cb8475a4f67433bb9))).get 24 12 (by decide) (by decide) (by decide)

theorem c01c9795bce9c23a0 : Universal (edge c3dfecbfbd709d9e6) 13 :=
  LeafCertificates.relabel c3dfecbfbd709d9e6 c891e24f3200d51f0 ([2, 12, 8, 7, 9, 10, 11, 3, 4, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @c0a4075ecfbec152e) (by decide)

theorem ce0e8951c1e8fa941 : Universal (edge c0d7e1d82a27f8aa9) 16 :=
  LeafCertificates.relabel c0d7e1d82a27f8aa9 c07e655325636667d ([0, 1, 8, 7, 9, 10, 11, 3, 4, 5, 6, 2, 12, 13]).get false (by decide) (by decide) (by exact @c18b8debaa39fdb3d) (by decide)

theorem c35b966e8edcc771e : Universal (edge cb281febf73de1a44) 9 :=
  LeafCertificates.relabel cb281febf73de1a44 ce840327fde66e9c7 ([4, 5, 6, 7, 8, 3, 0, 1, 2]).get true (by decide) (by decide) (by exact @c2141ac28bacf4936) (by decide)

theorem cdf7dd6968907cb8d : Universal (edge ce200acd9d226e121) 17 :=
  LeafCertificates.relabel ce200acd9d226e121 c8f3a03dbbd685f5f ([0, 1, 8, 7, 9, 10, 11, 3, 4, 5, 6, 2, 12, 13, 14]).get false (by decide) (by decide) (by exact @cfe740059fafa33de) (by decide)

theorem c58140d3f2971e90e : Universal (edge cc987f248b28e541d) 18 :=
  LeafCertificates.relabel cc987f248b28e541d c59874480bd7fcd75 ([0, 1, 8, 7, 9, 10, 11, 3, 4, 5, 6, 2, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c0a03e23cb6331841) (by decide)

def c93ca29e8ea8c9e36 : Rule (edge c17c88a9c137a6553) :=
  labelled_rule c17c88a9c137a6553 cb543ae73895e6e08 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cce19f96eb11cfd74) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c972a75d83288ddbe : Universal (edge c422e53258900aae1) 10 :=
  by_window ([c2cee6795d8934332, cfa3d9358f8e0c193] : List (Rule (edge c422e53258900aae1))).get 10 0 4 (by decide) (by decide)

theorem cdb8257e55f5cd87f : Universal (edge c5af1cf32f2c01a59) 20 :=
  LeafCertificates.relabel c5af1cf32f2c01a59 cd801021340a390ea ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17]).get false (by decide) (by decide) (by exact @c60ca1d5076fe6bcf) (by decide)

theorem cec1d60857c094bc3 : Universal (edge ca4c59c573b658e6c) 18 :=
  LeafCertificates.relabel ca4c59c573b658e6c c764e60e81e8b8fe4 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c438172ada27d8fb8) (by decide)

theorem c74ebe4f07d1df4b0 : Universal (edge c25c1a406361ce692) 19 :=
  LeafCertificates.relabel c25c1a406361ce692 cfe9366bcf034722d ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c2419a22ffa961b08) (by decide)

theorem c257278b751016114 : Universal (edge cc681b1117a8c35b2) 20 :=
  LeafCertificates.relabel cc681b1117a8c35b2 c4769fad1feb54d45 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17]).get false (by decide) (by decide) (by exact @c48bbd3f8816c0d9c) (by decide)

theorem cec4d236433b54fb3 : Universal (edge c7bbe3dda150f45d2) 19 :=
  LeafCertificates.relabel c7bbe3dda150f45d2 c2e08e1a70d938f1a ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c452da2198e46c408) (by decide)

def caac47596d5fd561b : Rule (edge c2587c88af4e9753a) :=
  labelled_rule c2587c88af4e9753a c0c58b722db5aa53d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c970e71a2703c7650) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c501a4aa636a38c0c : Universal (edge cd864f8e1b7eef9f4) 13 :=
  LeafCertificates.relabel cd864f8e1b7eef9f4 cdcafe68129452201 ([0, 1, 8, 7, 9, 10, 11, 3, 4, 5, 6, 2, 12]).get false (by decide) (by decide) (by exact @c3535b99e2948d220) (by decide)

def c2d828f9a5407b835 : Rule (edge c439c7a133549484c) :=
  labelled_rule c439c7a133549484c cd58ecad440533ce1 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @cdf97e6fb59d0d2a1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9d49daddc76374c1 : Rule (edge caa45bc3deaa9d8f5) :=
  labelled_rule caa45bc3deaa9d8f5 c997eb27059c8e16c c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c703a94c75a1ee646) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdedd3c1806dbb904 : Rule (edge c4c38217280076c3d) :=
  labelled_rule c4c38217280076c3d c33662acc336579fe c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cca60d1dd54bdbd66) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf8c06be2dfaf73f0 : Universal (edge c0c9f3f860add403a) 20 :=
  LeafCertificates.relabel c0c9f3f860add403a c007465272cc4e781 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17]).get false (by decide) (by decide) (by exact @c4acb942c7ca1b47e) (by decide)

theorem c40028e7bb6cf3a87 : Universal (edge cd84d84bf02045e32) 18 :=
  LeafCertificates.relabel cd84d84bf02045e32 c17d39e61c025874e ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c8cc10a43d396a810) (by decide)

theorem c665cc19ed2ac4651 : Universal (edge cd718b41da6ac9de0) 19 :=
  LeafCertificates.relabel cd718b41da6ac9de0 c91a9a37b9bad9281 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c9feb896bec6a8b39) (by decide)

theorem c935a8aa0d04e0eac : Universal (edge c9ed29b9d513ded14) 20 :=
  LeafCertificates.relabel c9ed29b9d513ded14 c41c56dc63f3b00b4 ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17]).get false (by decide) (by decide) (by exact @cae51830c2449e556) (by decide)

theorem ca6df0ff4672fff3c : Universal (edge cb8d0fa6dfcb576de) 19 :=
  LeafCertificates.relabel cb8d0fa6dfcb576de cb63ca1a3898f636e ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c1197f891a0ad6e64) (by decide)

theorem c98dbd8306b30dfee : Universal (edge c4db0c5360c6b0628) 11 :=
  by_window ([c1f1c5f6c6b30669b, c1c14d2a863d8262c] : List (Rule (edge c4db0c5360c6b0628))).get 11 4 0 (by decide) (by decide)

def c7a62f8e516b54727 : Rule (edge ca02c9fdc6110fd6f) :=
  labelled_rule ca02c9fdc6110fd6f c87e7b897863e55bd c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @cd6534283c4e7d45b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c384c1ed9e43e8f1f : Rule (edge c5f15459eb5f0effa) :=
  labelled_rule c5f15459eb5f0effa c047851abdbc3a4b0 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c955c091977c90570) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c26b9a7ccd45a2fb6 : Rule (edge ce8762efb7f8aa55b) :=
  labelled_rule ce8762efb7f8aa55b c363d43bd3d13ee71 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c1102cdcabd14fa67) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c792c5a3402b59002 : Rule (edge cc394801011682482) :=
  labelled_rule cc394801011682482 cc3f62f8b4f2655c9 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c0cae633997ccff80) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c269fdb2f7e225371 : Universal (edge cb56f6fd01ff6e48e) 13 :=
  LeafCertificates.relabel cb56f6fd01ff6e48e cee5cdd75a79d5953 ([0, 1, 8, 9, 2, 3, 4, 10, 5, 6, 7]).get true (by decide) (by decide) (by exact @c00fcb6c5654e6848) (by decide)

theorem c9877e800d045fb42 : Universal (edge cbedd94145d867a08) 12 :=
  LeafCertificates.relabel cbedd94145d867a08 c358fd282ebf20643 ([0, 5, 6, 3, 4, 7, 8, 9, 1, 2]).get true (by decide) (by decide) (by exact @c28fe4c45faec73df) (by decide)

theorem cf4f98de3bd896e41 : Universal (edge c549301e6fb46e2d1) 14 :=
  by_window ([cab3a83a1c41add0f, c358d436d1fd1d1bd] : List (Rule (edge c549301e6fb46e2d1))).get 14 3 4 (by decide) (by decide)

theorem c47656cc55d752742 : Universal (edge c98ad6947fe5c99a8) 11 :=
  LeafCertificates.relabel c98ad6947fe5c99a8 ce0d6f4434fd4c1a2 ([2, 1, 3, 4, 0, 8, 9, 5, 6, 7]).get false (by decide) (by decide) (by exact @cf9128c349402e635) (by decide)

theorem c1f04a59d147b9041 : Universal (edge cf780bd4b764f636b) 16 :=
  by_window ([c1c09ef7573be1f28, c59ee75b358e43728] : List (Rule (edge cf780bd4b764f636b))).get 16 4 4 (by decide) (by decide)

theorem c42fdb0261f7918b3 : Universal (edge c5e258d1694c0a8f2) 11 :=
  LeafCertificates.relabel c5e258d1694c0a8f2 c05b01a9054ac4175 ([5, 1, 0, 2, 3, 4, 6, 7, 8]).get false (by decide) (by decide) (by exact @ceaa10362d3b57e52) (by decide)

theorem c617e33f5e67ba4b4 : Universal (edge cde97d9cea5027522) 13 :=
  LeafCertificates.relabel cde97d9cea5027522 c26d46c90d56aa6a7 ([0, 1, 8, 2, 3, 4, 9, 10, 5, 6, 7]).get true (by decide) (by decide) (by exact @c84434fb3b4808ec5) (by decide)

theorem ca2bfeb49cb87d931 : Universal (edge c43118bd6fa0888de) 13 :=
  LeafCertificates.relabel c43118bd6fa0888de c1544664b3ca3a48a ([6, 1, 0, 2, 3, 4, 5, 10, 7, 8, 9]).get false (by decide) (by decide) (by exact @cdfb83088f8300df2) (by decide)

def c46e1465b0db06fb0 : Rule (edge c4530471bdb61336a) :=
  labelled_rule c4530471bdb61336a c23c160a343dda29e c6b16ee81fbae4f6a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c36af1519d2eec79d) (by decide) (by decide)

def c47b61a3ebbb0e3f8 : Rule (edge c614ffa999f958e97) :=
  labelled_rule c614ffa999f958e97 c7f26bb9220e70106 cebacce2062298c0e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 4]).get
    8 9 (by exact @ccc703347109a2ab0) (by exact @ccf640da14b2c99a8) (by decide) (by decide)

theorem cc8936d785f4ff0a8 : Universal (edge c0a2dbd4cfe41978a) 13 :=
  LeafCertificates.relabel c0a2dbd4cfe41978a c7117a70d9d2704e7 ([0, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3]).get false (by decide) (by decide) (by exact @cb45e006870120d03) (by decide)

theorem c51ff4528356ab2bc : Universal (edge c3be68dfff1bee392) 18 :=
  by_window ([cfe7c8295f8928e07, c263907bd62f1a6df] : List (Rule (edge c3be68dfff1bee392))).get 18 5 4 (by decide) (by decide)

theorem c5ae10ead752ea56b : Universal (edge c27bd19cb09b7d512) 20 :=
  by_window ([c028939337d8b6a96, cf034fe5572a08858] : List (Rule (edge c27bd19cb09b7d512))).get 20 5 5 (by decide) (by decide)

theorem c50205e3e4f26fe1a : Universal (edge ce2bb8a611b15c87e) 10 :=
  LeafCertificates.relabel ce2bb8a611b15c87e c13f3c88b10a63b7a ([0, 7, 3, 4, 1, 2, 5, 6]).get false (by decide) (by decide) (by exact @c8d75894df20300d5) (by decide)

theorem c380e4e26220d8fa8 : Universal (edge c0e0c832e3808a737) 9 :=
  by_window ([cb2165c04609e57ba, c3180729bba78acd5] : List (Rule (edge c0e0c832e3808a737))).get 9 2 2 (by decide) (by decide)

theorem s80pruned (j e : ℕ) (small : 12+j<17) (enough : s80coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c29226e1292f35839) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce4a5a5184621c090 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ca9c17f7a0c6bbef0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1f5fb94cba736e0c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c973b829c47d17673) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7825e7aa141c55e7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c6f627c847a56fa2d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c14d5d2c6b7060f3e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c986f76e91a5cf9f9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cce583d5e4a072bf9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cfe3f88890ab92a71) (by omega)

theorem c45e9d65fcaf2ca6b : Universal (edge cc7956937380d8bb7) 16 :=
  by_window ([ca28780ff773a6f69, c1511f11592bccdde, cac1fb5f87fd7d1e0] : List (Rule (edge cc7956937380d8bb7))).get 16 3 3 (by decide) (by decide)

def cb45d3b50883382bf : Rule (edge cda7861a5bd2799e2) :=
  labelled_rule cda7861a5bd2799e2 c39922b1b82fd3bdd c052d6f4e540d081b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @ce16744db55a06610) (by decide) (by decide)

def cba9ed531d3e4475e : Rule (edge c23ada2033e4a329b) :=
  labelled_rule c23ada2033e4a329b c39922b1b82fd3bdd c938147f8bed3b2a4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c5c4529183d5d4da8) (by decide) (by decide)

def cd20a73354fc7521a : Rule (edge ce94c0bf139a3cb10) :=
  labelled_rule ce94c0bf139a3cb10 c333a878e83ea8d96 c7b53e1d3e0816f4a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cda481977ee2ea585) (by decide) (by decide)

def c8853f1ef19b86726 : Rule (edge ce94c0bf139a3cb10) :=
  labelled_rule ce94c0bf139a3cb10 c506505ea77394bb5 c052d6f4e540d081b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @ce16744db55a06610) (by decide) (by decide)

def ce3b5d20ea6aff952 : Rule (edge cccb1c57bfd77566b) :=
  labelled_rule cccb1c57bfd77566b c333a878e83ea8d96 c871c97bf664a9eda ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c2ad5c421d6e58a5e) (by decide) (by decide)

theorem c36f2e1e91964af3f : Universal (edge c75a2668947f1a0ea) 11 :=
  by_window ([ce3562b0cf0174b2c, cad22c021d6ae8a05] : List (Rule (edge c75a2668947f1a0ea))).get 11 2 3 (by decide) (by decide)

def ca8cf989953536929 : Rule (edge cfc0dc2b48456cc91) :=
  labelled_rule cfc0dc2b48456cc91 c3e2c7fa60d5aaeb4 c052d6f4e540d081b ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @ce16744db55a06610) (by decide) (by decide)

def c123affd14169866e : Rule (edge c416120aba62e2f0e) :=
  labelled_rule c416120aba62e2f0e ce9a9fe1773e586bb c052d6f4e540d081b ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @ce16744db55a06610) (by decide) (by decide)

def ccbc4a902016c1814 : Rule (edge c461c8d1a075b413e) :=
  labelled_rule c461c8d1a075b413e c7f26bb9220e70106 c052d6f4e540d081b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @ce16744db55a06610) (by decide) (by decide)

theorem c2646d2c32328cff8 : Universal (edge ced7a0b04f42ac413) 13 :=
  LeafCertificates.relabel ced7a0b04f42ac413 cdb9cc232a856da6e ([0, 5, 6, 10, 7, 8, 9, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @cb43e51dcf9c85564) (by decide)

def cc6e1173bb55577e6 : Rule (edge ce5568b230f5978ae) :=
  labelled_rule ce5568b230f5978ae c333a878e83ea8d96 c2a4c29d3230d5c8b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c11d5443d4d3f27c2) (by decide) (by decide)

def ce12f1c0684adfa8d : Rule (edge c22f3550ab643ad1a) :=
  labelled_rule c22f3550ab643ad1a c7ddeef77b9c9bfdf c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cb911355224fe719d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0a82c343a69f071f : Rule (edge c548f162bae09fa00) :=
  labelled_rule c548f162bae09fa00 c39922b1b82fd3bdd ceab36a1b5b5247bd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @cfdee2f85a971cda4) (by decide) (by decide)

def caaa809f8c61d5c63 : Rule (edge c7f9714edd5a741f3) :=
  labelled_rule c7f9714edd5a741f3 c39922b1b82fd3bdd c1fb818b3428957d5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @cdc848ae432f0d5fc) (by decide) (by decide)

def c58706dfd3e463a9c : Rule (edge ca24a3d308bf76cd7) :=
  labelled_rule ca24a3d308bf76cd7 c7ab5dbcb8b854047 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c9e1bcb3785514853) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c91d5044e793b36e0 : Rule (edge cb9199c74ed7bbe4e) :=
  labelled_rule cb9199c74ed7bbe4e c39922b1b82fd3bdd cb091f0e96bc65849 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c2998c778f25391ad) (by decide) (by decide)

theorem c45dcbb1cc76125d4 : Universal (edge cd2e9b6fb3d092c68) 18 :=
  by_window ([cf56762725a77e9fb, c5737def88ab4365f, cb0fbb55fd03c7b8f] : List (Rule (edge cd2e9b6fb3d092c68))).get 18 5 0 (by decide) (by decide)

theorem s83pruned (j e : ℕ) (small : 12+j<19) (enough : s83coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c5c37465d5e313b1d) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5c2e604e1bdeb4d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c84464f003817a30b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc26a78ad84def58f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c846f926b01ecf32c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c185c5b9627047de6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c2b61520fcdc5c5d9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb53cffc34e167650 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cbc239e0f0e6430db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6a577295c16666f4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c8cf654ae2ec38f24) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5ce0a99813ba8fe5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @ca1a4b0b3da34c5a5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c27984160dd5f37ec (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf7d970eba1b3e63d) (by omega)

theorem c7c6dab6fdfe633d1 : Universal (edge c5eba1c969370e1bb) 13 :=
  LeafCertificates.relabel c5eba1c969370e1bb cc19ad976470ed717 ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @cae0b225e563c4b23) (by decide)

theorem c12189c0912f52bf3 : Universal (edge c5459bbb4b33b7788) 11 :=
  by_window ([cdd19507059bec2f1, c527acfb5f72adcb3] : List (Rule (edge c5459bbb4b33b7788))).get 11 5 0 (by decide) (by decide)

theorem c396aaedd1f2dbe1f : Universal (edge c1961079bacf5ec7f) 10 :=
  by_window ([ce22988115a812c7e, c550782d0a01b6703] : List (Rule (edge c1961079bacf5ec7f))).get 10 4 0 (by decide) (by decide)

def c5032515f9fad4832 : Rule (edge cfec1596b3f73adbe) :=
  labelled_rule cfec1596b3f73adbe c99fa51707ff99e79 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @ccf6f5ee79400b7a5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf95e7ec2306fa589 : Universal (edge cde3d68767b84b76b) 11 :=
  by_window ([c37f78c0cdc3d1a64, c009f24c7185a3345, cf5031af84e1d81b1] : List (Rule (edge cde3d68767b84b76b))).get 11 2 4 (by decide) (by decide)

def c3c2c0cff9eb99e3c : Rule (edge ca7526be13743925e) :=
  labelled_rule ca7526be13743925e c39922b1b82fd3bdd cd354394b1db4d05e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 16 (by exact @c066a270a282d42d0) (by exact @cec20318a0072f5c0) (by decide) (by decide)

def c2e0a52179b24d289 : Rule (edge c5175c9a35d277aca) :=
  labelled_rule c5175c9a35d277aca c39922b1b82fd3bdd c2befeb6a884f5e39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c22467a2d5fa0a20f) (by decide) (by decide)

def c3269af4c8e68d3a7 : Rule (edge c9a140e1274c6dd26) :=
  labelled_rule c9a140e1274c6dd26 c39922b1b82fd3bdd c124480314fdc1e74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c4b0cb0c63f54ed42) (by decide) (by decide)

def cf7a4c1d6c26259d9 : Rule (edge c07cf9900e1ed6da6) :=
  labelled_rule c07cf9900e1ed6da6 c39922b1b82fd3bdd c13436b2e0b85b8e5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @cced6fd2b8e876407) (by decide) (by decide)

def c3c7bba7b3b69ad46 : Rule (edge cfc4ba77b6cac9775) :=
  labelled_rule cfc4ba77b6cac9775 c89b7674f44732a3f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @ce9318cd85b984447) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6642b189836d50d0 : Universal (edge cbb856ac26571f076) 10 :=
  LeafCertificates.relabel cbb856ac26571f076 c529bb8597f8d5713 ([5, 4, 0, 1, 2, 3, 6, 7]).get true (by decide) (by decide) (by exact @c5b9f08abe4b100c2) (by decide)

theorem c52ef71569d6aa936 : Universal (edge c7cc7db55cbb36325) 10 :=
  LeafCertificates.relabel c7cc7db55cbb36325 c13f3c88b10a63b7a ([0, 7, 4, 1, 2, 5, 6, 3]).get true (by decide) (by decide) (by exact @c8d75894df20300d5) (by decide)

theorem c0320c3cc2f17e56c : Universal (edge ca370b3a1245b30b9) 12 :=
  by_window ([c29a3fb751218ad4d, c2e4bdcb10e8bd08c] : List (Rule (edge ca370b3a1245b30b9))).get 12 6 0 (by decide) (by decide)

def c9233fd5cbb0ef1a1 : Rule (edge c0315f75bec4ca159) :=
  labelled_rule c0315f75bec4ca159 c39922b1b82fd3bdd c09c8161f3d7852bd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @ceeb761fe717f695e) (by decide) (by decide)

def ce50cb221bf3e0f7d : Rule (edge cce76162d110a5245) :=
  labelled_rule cce76162d110a5245 c39922b1b82fd3bdd c4f903188d0411a7b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c092ef39dc485508e) (by decide) (by decide)

theorem cb1f4fc6019e292e5 : Universal (edge cd613f4a70a0b5d2c) 13 :=
  LeafCertificates.relabel cd613f4a70a0b5d2c c033f7108dab239b7 ([0, 5, 6, 7, 8, 9, 10, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @cbf0e37adfb4fcdb2) (by decide)

theorem ce2f3e0ab878be97a : Universal (edge ce54c1f5dd28ee73f) 12 :=
  LeafCertificates.relabel ce54c1f5dd28ee73f c6ab0015bd0a80c81 ([0, 5, 6, 7, 8, 9, 2, 1, 3, 4]).get false (by decide) (by decide) (by exact @c5fd3cbe875b839ce) (by decide)

theorem c27a10c0e969eb839 : Universal (edge cacd5d44d386cd7a0) 14 :=
  by_window ([c15d40f06000d1cd3, ce2e7bc5a1dc5c3ae] : List (Rule (edge cacd5d44d386cd7a0))).get 14 3 4 (by decide) (by decide)

theorem c4f596d80c979de66 : Universal (edge c2c22269a4799bb61) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2c22269a4799bb61))).get ([caacff35b6c5eb5b5] : List (PortOrder.Rule (edge c2c22269a4799bb61))).get 22 11 (by decide) (by decide) (by decide)

theorem c03103f2350a3979b : Universal (edge c4a7f4c7bc8e22e80) 12 :=
  LeafCertificates.relabel c4a7f4c7bc8e22e80 c5eae2b08ab6c43da ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11]).get false (by decide) (by decide) (by exact @c6e5944b8e7c40df7) (by decide)

theorem c40fb4e36c3122944 : Universal (edge c2ab32232faba5a59) 13 :=
  LeafCertificates.relabel c2ab32232faba5a59 c62611521a2e03098 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11, 12]).get false (by decide) (by decide) (by exact @c6c1660ded6b9a9bf) (by decide)

theorem ca7d81a42c02e9d79 : Universal (edge c7f34b15c97239ece) 12 :=
  LeafCertificates.relabel c7f34b15c97239ece c27f5d0888828a199 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem c85887d734f67d9e4 : Universal (edge c25a231d47d9f7c55) 12 :=
  LeafCertificates.relabel c25a231d47d9f7c55 c78d47a8e9917fd50 ([5, 6, 7, 8, 1, 2, 3, 4, 9, 0, 10]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cf7aecec8859e150a : Universal (edge cfe85379fcf667e4d) 13 :=
  LeafCertificates.relabel cfe85379fcf667e4d c875f1e58602ed998 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @cd845e86cda0eaea9) (by decide)

theorem c5467e081bb243159 : Universal (edge cc654af77302828b4) 14 :=
  LeafCertificates.relabel cc654af77302828b4 cd6d05cbfb9e94ac4 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cb98698b572a81ff6) (by decide)

theorem c3f9df3f2535f01bb : Universal (edge c4124cac1424e20ca) 15 :=
  LeafCertificates.relabel c4124cac1424e20ca c12e082247e662f4b ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c6711c352c8efe93d) (by decide)

theorem c6bf50215c3915e16 : Universal (edge c1c4716eb2448a8d0) 16 :=
  LeafCertificates.relabel c1c4716eb2448a8d0 c4b10e91dadccae49 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cc079161383afedbe) (by decide)

theorem c7e4959d69d49e4d9 : Universal (edge c95d591c716723d43) 13 :=
  LeafCertificates.relabel c95d591c716723d43 c4ad0abe317c70f7b ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @cb749a47362d6dd38) (by decide)

theorem cf97e9f77d572c2dd : Universal (edge c75ee294604e8dda8) 14 :=
  LeafCertificates.relabel c75ee294604e8dda8 c3e6487ef4db59851 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cf5ead38d9358485f) (by decide)

theorem cd34a2a785482f104 : Universal (edge ce90994f52b05b79c) 15 :=
  LeafCertificates.relabel ce90994f52b05b79c c8932e7373d7e02fc ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c1b4b7de897a987d4) (by decide)

theorem c2476b46c62ad7d95 : Universal (edge cc10c373451086af7) 16 :=
  LeafCertificates.relabel cc10c373451086af7 cc9f46d9c48448070 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c0c45c1b467b1b87e) (by decide)

theorem c9b9f2509dd1ecccb : Universal (edge c2d76a2c137cb4916) 14 :=
  LeafCertificates.relabel c2d76a2c137cb4916 ceeed238d9d1b0881 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @c8ea35e0a7df8af21) (by decide)

theorem c7816a22f9c847f6c : Universal (edge cd66908d785c485a2) 15 :=
  LeafCertificates.relabel cd66908d785c485a2 cceedb13ec03da896 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c63d8278837271dfa) (by decide)

theorem c75c415f9a17efd10 : Universal (edge c19bd9db663c134d3) 16 :=
  LeafCertificates.relabel c19bd9db663c134d3 c40f69b94a6c6a7ae ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cbc8504fcaa836f39) (by decide)

theorem cd56a6eec83cbb067 : Universal (edge ce23f03d8867ff812) 15 :=
  LeafCertificates.relabel ce23f03d8867ff812 c2427908969e8320f ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c8b08b115381bc6c0) (by decide)

theorem c091d21cd4d1e03cf : Universal (edge c60e44bba6ee6a85f) 12 :=
  LeafCertificates.relabel c60e44bba6ee6a85f ce53dbd5099375142 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get false (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem c561862666099ad54 : Universal (edge c2d0551c1c72e7208) 12 :=
  LeafCertificates.relabel c2d0551c1c72e7208 cff45595defe678a4 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11]).get false (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem c54fe8d19beccc037 : Universal (edge cb48075019d852b0f) 13 :=
  LeafCertificates.relabel cb48075019d852b0f ca2d3676af074cf83 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11, 12]).get false (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem c5acf7418b9baf734 : Universal (edge c0a42be2bc058ca0e) 12 :=
  LeafCertificates.relabel c0a42be2bc058ca0e c78d47a8e9917fd50 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem ce52569a0168ae584 : Universal (edge c2adc46a2d8a7d038) 13 :=
  LeafCertificates.relabel c2adc46a2d8a7d038 cf56545ed6ee87023 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @cfa4b2bf83dd9b1f0) (by decide)

theorem c9da014102c16b976 : Universal (edge ce34250ba25b81b6a) 14 :=
  LeafCertificates.relabel ce34250ba25b81b6a c506bd7a6b0ced382 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @c06d93ce66a1f9c2c) (by decide)

theorem c386ae4445ed53480 : Universal (edge c3162064dfe77cdac) 15 :=
  LeafCertificates.relabel c3162064dfe77cdac c139d03ee0b4bca02 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c799235c1e2af230a) (by decide)

theorem cefbe151194c7928f : Universal (edge ce3d7e8304cc0af8f) 16 :=
  LeafCertificates.relabel ce3d7e8304cc0af8f cbfb9dc90a76091e0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c6b85abaf7c865ac2) (by decide)

theorem c99175f743f53ccb8 : Universal (edge cb891961f4d76dd7e) 13 :=
  LeafCertificates.relabel cb891961f4d76dd7e c3fbf778d0786516b ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @ccdb0585be39a4033) (by decide)

theorem c48bd5e61bd81441d : Universal (edge c46ed7fe6c53eb5d9) 14 :=
  LeafCertificates.relabel c46ed7fe6c53eb5d9 c7e8b5f5cbbb3148d ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cc2f186eb0857f0dc) (by decide)

theorem c979f0a3b423ccfac : Universal (edge c3914d40389fe58ea) 15 :=
  LeafCertificates.relabel c3914d40389fe58ea cf2b4fe7c17995d1b ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @cb54159f35f6695aa) (by decide)

theorem cc06b1e234c203f52 : Universal (edge c38dfff33f767f6bb) 16 :=
  LeafCertificates.relabel c38dfff33f767f6bb c00e124c23d3aefd5 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c05fe8e95d4cba7b2) (by decide)

theorem cd252daef4371b94f : Universal (edge c83b8a6e26ee37cae) 14 :=
  LeafCertificates.relabel c83b8a6e26ee37cae c66bc1ddcd9559a2e ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cb58abc78f39d7ae5) (by decide)

theorem cdd7361f7c1d83f4d : Universal (edge cc2bfca1269a2b164) 15 :=
  LeafCertificates.relabel cc2bfca1269a2b164 c0e21b24fc48c7e65 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c26db5f3ed9c1dfc7) (by decide)

theorem cf59e01893e6f5a34 : Universal (edge cdafdd16af510b12f) 12 :=
  LeafCertificates.relabel cdafdd16af510b12f c5b2427cc007e3941 ([0, 6, 7, 8, 9, 2, 3, 4, 5, 10, 1, 11]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c06f12ee3b779e007 : Universal (edge c884657fcf25d633a) 13 :=
  LeafCertificates.relabel c884657fcf25d633a caa4a918809db4dc3 ([12, 6, 7, 8, 9, 2, 3, 4, 5, 10, 1, 11, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c190aefdd11d416b9 : Universal (edge c729425db41cf7d2d) 14 :=
  LeafCertificates.relabel c729425db41cf7d2d c67996fa3f11938e2 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cd3dd95aa256ca23e) (by decide)

theorem c61fdcafbeb71fc41 : Universal (edge c238bf872bcf99026) 15 :=
  LeafCertificates.relabel c238bf872bcf99026 c85b7e23e6b1ee20c ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c494aab20d17c5f9e) (by decide)

theorem c3bfb2ec1846f41c1 : Universal (edge c103e892606c732c5) 16 :=
  LeafCertificates.relabel c103e892606c732c5 c44b6896ff7a97ea0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @caec16810081ec79d) (by decide)

def c41477baacd26f27f : Rule (edge cd9bdb2d9f8d6c7ab) :=
  labelled_rule cd9bdb2d9f8d6c7ab c506505ea77394bb5 cd8b2cf1801e85e7e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c199da887df5baecb) (by decide) (by decide)

theorem c040ad484d035f5b4 : Universal (edge cc5c0755c0da504d8) 12 :=
  LeafCertificates.relabel cc5c0755c0da504d8 c5b2427cc007e3941 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c6a481ba74eac0970 : Universal (edge c6ad94603870a4b97) 13 :=
  LeafCertificates.relabel c6ad94603870a4b97 caa4a918809db4dc3 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11, 12]).get false (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c812c2276c78b8f9c : Universal (edge ca9cc8b2939e13d9a) 12 :=
  LeafCertificates.relabel ca9cc8b2939e13d9a c27f5d0888828a199 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get false (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem c49b8c993eed78258 : Universal (edge c510112052f3bb32b) 13 :=
  LeafCertificates.relabel c510112052f3bb32b cb05ad0c67a07c176 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @ce7cb31f3a37bc9d1) (by decide)

theorem c3289c76f86c4e6fd : Universal (edge c088466e4cdc5a178) 14 :=
  LeafCertificates.relabel c088466e4cdc5a178 c343530a9fa0d6937 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @c690dce94fdcf599e) (by decide)

theorem c94168513888d3fde : Universal (edge c05908949cd1025dc) 15 :=
  LeafCertificates.relabel c05908949cd1025dc c2cafa5c2707eb2bb ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @ce2468cc58c322171) (by decide)

theorem cf0eefa8450faa101 : Universal (edge c59a298d90b08ccda) 16 :=
  LeafCertificates.relabel c59a298d90b08ccda c5d50a88e93b6b2cd ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c7d7dc2af7230a590) (by decide)

theorem c2e8b254d57feb447 : Universal (edge c831e6b666eaaef12) 12 :=
  LeafCertificates.relabel c831e6b666eaaef12 cff45595defe678a4 ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11]).get true (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem c7ccc98f528323dee : Universal (edge c4892f094c41481b4) 13 :=
  LeafCertificates.relabel c4892f094c41481b4 ca2d3676af074cf83 ([12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11, 0]).get true (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem ce9d6eafb4a63afd9 : Universal (edge c14a81d9dcc03664d) 11 :=
  LeafCertificates.relabel c14a81d9dcc03664d cbb368a05b5d4b5d4 ([4, 5, 6, 7, 0, 8, 9, 1, 2, 3]).get true (by decide) (by decide) (by exact @cc32429031f2986bd) (by decide)

theorem c8c2a5abebbf0662f : Universal (edge c1c63e9a2c458a2c4) 12 :=
  LeafCertificates.relabel c1c63e9a2c458a2c4 c27f5d0888828a199 ([9, 0, 10, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem c48a821340b4dcc19 : Universal (edge ce74ac45d4b5323b4) 16 :=
  combine_pieces ce74ac45d4b5323b4 c39922b1b82fd3bdd c8421b4c4b5211b41 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c0bd319d588d8c0bf) (by decide) (by decide)

def c901ff35fbac148d8 : Rule (edge c34c653e42a60e923) :=
  labelled_rule c34c653e42a60e923 cf1caf74df9894487 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c567ee556e13fa8aa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8efac301bf6f2b72 : Rule (edge c12c88b8ffc33607b) :=
  labelled_rule c12c88b8ffc33607b c506505ea77394bb5 c6fba1069c4ec1dd6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @ca47d92ed1f911c95) (by decide) (by decide)

def c0df52fd4d95ef7b6 : Rule (edge c34c653e42a60e923) :=
  labelled_rule c34c653e42a60e923 c318e866e782d32cc c6fba1069c4ec1dd6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @ca47d92ed1f911c95) (by decide) (by decide)

theorem c6d8b28bd4eb669d9 : Universal (edge c3135f75b4123dd5c) 16 :=
  combine_pieces c3135f75b4123dd5c c39922b1b82fd3bdd cb5e7a8cc37fe2eb0 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c226284660dbb9cbb) (by decide) (by decide)

theorem c11b224d17d4a9992 : Universal (edge cabd6dcd9af3f26e4) 15 :=
  combine_pieces cabd6dcd9af3f26e4 c39922b1b82fd3bdd ccb89d19304ba995e ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c8720d4d46412de0c) (by decide) (by decide)

def c8a520f20ad83d261 : Rule (edge c9b15bf978d48d3c1) :=
  labelled_rule c9b15bf978d48d3c1 c302f0b5829cd5575 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c3c856e8d09d42c23) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cff61284df1b598a5 : Universal (edge cec1a123627e2b71a) 13 :=
  combine_pieces cec1a123627e2b71a c3e2c7fa60d5aaeb4 c815f6a65d2393ef7 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @c446cc96bbc4b7064) (by exact @c2c406244164e5db4) (by decide) (by decide)

noncomputable def c8f5f283a4ea170ab : PortOrder.Rule (edge c62888cf5d3a65f60) :=
  PortOrder.labelled c62888cf5d3a65f60 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7b9a91b3ed185f58 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7b9a91b3ed185f58 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2af4b64d9fd99651) (by exact @c7227043c9b76d235))
    c5754ffa472d3cb40 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c62888cf5d3a65f60.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7b9a91b3ed185f58 c506505ea77394bb5) p)) (c5754ffa472d3cb40 e.1) (c5754ffa472d3cb40 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4f568e2b9ec6d3b4 : PortOrder.Rule (edge c20ec069b7e68aaab) :=
  PortOrder.labelled c20ec069b7e68aaab (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbe26e3c7ff0d7d97 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbe26e3c7ff0d7d97 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c888b00d60c71f848) (by exact @c7227043c9b76d235))
    cc20005f45a7db2df (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c20ec069b7e68aaab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbe26e3c7ff0d7d97 c506505ea77394bb5) p)) (cc20005f45a7db2df e.1) (cc20005f45a7db2df e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cffb62426463f88dc : Rule (edge c1c5ce25d967f5aef) :=
  labelled_rule c1c5ce25d967f5aef c506505ea77394bb5 c4be51512abbf1a8f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cbc51d16ebbc2d342) (by decide) (by decide)

def c72b87e1c0675246b : Rule (edge cada29c9f4a10e73f) :=
  labelled_rule cada29c9f4a10e73f c506505ea77394bb5 c4733e2cf47bac1a5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce26429a28e8fbcd1) (by decide) (by decide)

def cbeb375ed9478bf58 : Rule (edge c30bd36c46dc25bc0) :=
  labelled_rule c30bd36c46dc25bc0 c506505ea77394bb5 c5d9e6eb5a323b364 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cfe4aa17a8601c440) (by decide) (by decide)

def cd2683a478428aca1 : Rule (edge cdd92a483803d22d7) :=
  labelled_rule cdd92a483803d22d7 c506505ea77394bb5 cc3e22fb1c6b05a0e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cdbb67f3b1d5d3007) (by decide) (by decide)

def c8d7ef2e61f661991 : Rule (edge cad1b2706365cedde) :=
  labelled_rule cad1b2706365cedde c506505ea77394bb5 c77616d54de8b7ab2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cf5241ae4da463415) (by decide) (by decide)

def cf57438eb28df1ee9 : Rule (edge cad1b2706365cedde) :=
  labelled_rule cad1b2706365cedde c3957741d8e164015 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @caa2afbffcd667180) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c546cfc07af61e8ad : Rule (edge c4a85bb0bb15543f5) :=
  labelled_rule c4a85bb0bb15543f5 c506505ea77394bb5 cd9d4c9168824cce7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cde8efcb56111cc1c) (by decide) (by decide)

def c3c911686228851ca : Rule (edge cae7dd1ba0a3e4477) :=
  labelled_rule cae7dd1ba0a3e4477 c506505ea77394bb5 c6e1a332bf9a11b06 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c102a60df1a376078) (by decide) (by decide)

def c7a3a5f6bb5842064 : Rule (edge c794e1505994363f7) :=
  labelled_rule c794e1505994363f7 c506505ea77394bb5 c8aafd80afbbf313b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c0afa69a00985c6e8) (by decide) (by decide)

def cb4140f0477784f60 : Rule (edge c74300c364189ec18) :=
  labelled_rule c74300c364189ec18 cc41115d31640a09c cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

def c63db35c4ce09b13b : Rule (edge cda15b665f36b297d) :=
  labelled_rule cda15b665f36b297d c506505ea77394bb5 cc9af6e1864ed6a20 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c026e2c0044826a64) (by decide) (by decide)

def ca8bee28b8199f6ea : Rule (edge c6eeafd37b56d834b) :=
  labelled_rule c6eeafd37b56d834b c506505ea77394bb5 c5ea7514869895562 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5fce9ca098e5bef6) (by decide) (by decide)

def c978e7e4616e148d9 : Rule (edge cd78ea0cd13937b30) :=
  labelled_rule cd78ea0cd13937b30 c506505ea77394bb5 cf01c48bdeb00700b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c92111abe559306c3) (by decide) (by decide)

def c69c2897b69c2f4d6 : Rule (edge ca51802697f9a225a) :=
  labelled_rule ca51802697f9a225a c610b7f39ce6e06a1 c9f960333a6480ad4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c3ff44609582dd6e6) (by decide) (by decide)

def cb58eaaf9fe7f1774 : Rule (edge c704b553183dc0903) :=
  labelled_rule c704b553183dc0903 c8fc51f7eb37c7936 c9f960333a6480ad4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c3ff44609582dd6e6) (by decide) (by decide)

def cd8d7bb2775e15d31 : Rule (edge c9d5d73e73754e76e) :=
  labelled_rule c9d5d73e73754e76e c506505ea77394bb5 c9506a73e5fda9d3b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c01bb05ad2266ef74) (by decide) (by decide)

def c560e93fa7b998c10 : Rule (edge c1bb45a4bc0cbb6d6) :=
  labelled_rule c1bb45a4bc0cbb6d6 c506505ea77394bb5 c8a28092b1cbe6e03 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c5fbf3c949d7e660f) (by decide) (by decide)

def cc29f82a55275a5e4 : Rule (edge c4f557e47b81c57ce) :=
  labelled_rule c4f557e47b81c57ce c23c160a343dda29e c5b9e4c6f5b74d9ca ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @cce31dcc97c45c263) (by decide) (by decide)

theorem c78ea424d003fae49 : Universal (edge c2d79b75f07c5da4b) 22 :=
  ScoreSeed.by_scores ([c8be4949e64eabf24, c5fa4f576e855238c] : List (Rule (edge c2d79b75f07c5da4b))).get 22 9 12 (by decide) ccf4fb4621ecdc329

theorem c7bed4b43516fc0d4 : Universal (edge c1a8ea633b57aae9d) 13 :=
  LeafCertificates.relabel c1a8ea633b57aae9d c5e35df0add237a42 ([12, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]).get true (by decide) (by decide) (by exact @c85ee37288291f4e7) (by decide)

theorem c8aad9ffd277ead90 : Universal (edge ca944010c12faf6c9) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca944010c12faf6c9))).get ([c9b3132544f1a453c] : List (PortOrder.Rule (edge ca944010c12faf6c9))).get 30 15 (by decide) (by decide) (by decide)

theorem c3928851ff4b6946a : Universal (edge cf4757520ec59d603) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf4757520ec59d603))).get ([cd610cbd9b27426ff] : List (PortOrder.Rule (edge cf4757520ec59d603))).get 32 16 (by decide) (by decide) (by decide)

theorem c909f420328674859 : Universal (edge cd89153f104c23695) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd89153f104c23695))).get ([ca8367129c896486d] : List (PortOrder.Rule (edge cd89153f104c23695))).get 34 17 (by decide) (by decide) (by decide)

theorem c2bfd291aae2d832b : Universal (edge cf0ddacf20d5f4759) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf0ddacf20d5f4759))).get ([c9f37e83e773bbd84] : List (PortOrder.Rule (edge cf0ddacf20d5f4759))).get 36 18 (by decide) (by decide) (by decide)

theorem c84f53a5f37923037 : Universal (edge c26abffbcea4352c8) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c26abffbcea4352c8))).get ([c7b9ef4d374997ca4] : List (PortOrder.Rule (edge c26abffbcea4352c8))).get 38 19 (by decide) (by decide) (by decide)

theorem ccd3efa49f2fc79e4 : Universal (edge cb693ab6879200565) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb693ab6879200565))).get ([c85ce2396277b1269] : List (PortOrder.Rule (edge cb693ab6879200565))).get 40 20 (by decide) (by decide) (by decide)

theorem c2c0d2c11718c3155 : Universal (edge c30874e0d1f7d8662) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c30874e0d1f7d8662))).get ([cd80efafd63ca26ad] : List (PortOrder.Rule (edge c30874e0d1f7d8662))).get 42 21 (by decide) (by decide) (by decide)

theorem c85a311c0116526f2 : Universal (edge ccddf7a3a4c535941) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccddf7a3a4c535941))).get ([c0d0a4e1d299875be, c34240b3b5c31cba8] : List (PortOrder.Rule (edge ccddf7a3a4c535941))).get 29 14 (by decide) (by decide) (by decide)

def c2ee5a745e97a957a : Rule (edge c046ff8468ba7fa7b) :=
  labelled_rule c046ff8468ba7fa7b c67223ac0342a4a78 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cbd4fc2231d52eca4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1360b786f55e3e27 : Universal (edge cfb5f1124bf932da1) 20 :=
  combine_pieces cfb5f1124bf932da1 c4a0df04e3fd216fe c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 10 (by exact @c6eed5316de261b82) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c2fcc91f334fe277e : Universal (edge c6e34bafdeb072853) 13 :=
  LeafCertificates.relabel c6e34bafdeb072853 c12c14c9a5018381c ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @c4ad3226a56a898c1) (by decide)

def c25a9eaccccbc3ed3 : Rule (edge cc2259baac7f8356d) :=
  labelled_rule cc2259baac7f8356d ce8983383585c78fd c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c5c5e5bf10de15b05) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c620d4b60df567e4e : Universal (edge c591a805493cda704) 22 :=
  combine_pieces c591a805493cda704 cc41115d31640a09c c83f94773871d9189 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c531d89ddfd732936) (by exact @c2b47d0dc708b7aa6) (by decide) (by decide)

noncomputable def c70beca5d8b7e738c : PortOrder.Rule (edge c2eff4c8dda52a807) :=
  PortOrder.labelled c2eff4c8dda52a807 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd17a75ed7ec89f10 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd17a75ed7ec89f10 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7db992d0e0bd798c) (by exact @c7227043c9b76d235))
    caacbac06ed8fc89f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2eff4c8dda52a807.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd17a75ed7ec89f10 c506505ea77394bb5) p)) (caacbac06ed8fc89f e.1) (caacbac06ed8fc89f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cc8a2caef1fcf26c0 : Universal (edge c9ffd27ef87178c1a) 19 :=
  combine_pieces c9ffd27ef87178c1a c7418b8638e50187b cccbd120e27151e1b ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @cbb14a10011d92a8e) (by exact @ce5b78253f6eaa3f2) (by decide) (by decide)

def ced2b470561fafbe0 : Rule (edge c680ae78eb4aa5273) :=
  labelled_rule c680ae78eb4aa5273 ce956fe6314621145 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c93797f7e2880c3fb) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca6b84e6ad335e360 : Universal (edge cfe3c1e357ba40203) 12 :=
  LeafCertificates.relabel cfe3c1e357ba40203 c2a4c29d3230d5c8b ([1, 0, 3, 4, 5, 6, 7, 2]).get true (by decide) (by decide) (by exact @c11d5443d4d3f27c2) (by decide)

theorem cae4e3a2605f608b3 : Universal (edge c76135e14732a3197) 12 :=
  LeafCertificates.relabel c76135e14732a3197 cef1ba6dc66b9d0e9 ([0, 7, 8, 9, 2, 1, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @cc8246749a8c928bd) (by decide)

def c6aecdca064139314 : Rule (edge ce3f9bac61ab73c7b) :=
  labelled_rule ce3f9bac61ab73c7b c506505ea77394bb5 c8bde85d50a35d913 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c04a245816b9e396e) (by decide) (by decide)

theorem c8d6e31a55bfbd367 : Universal (edge c0dd717827b9f810a) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0dd717827b9f810a))).get ([ccdecbaadac967287] : List (PortOrder.Rule (edge c0dd717827b9f810a))).get 28 14 (by decide) (by decide) (by decide)

theorem c67870cad848ba525 : Universal (edge cf5700415292a877a) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf5700415292a877a))).get ([cd7e2269a866cefd6] : List (PortOrder.Rule (edge cf5700415292a877a))).get 32 16 (by decide) (by decide) (by decide)

theorem c1087a2f633f8b5b2 : Universal (edge c507fc07308a0a654) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c507fc07308a0a654))).get ([ca3519edec3064fa1] : List (PortOrder.Rule (edge c507fc07308a0a654))).get 34 17 (by decide) (by decide) (by decide)

theorem cff95ace5593e20c3 : Universal (edge cfb89e5388a3cf64e) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfb89e5388a3cf64e))).get ([c28b9b264d31e65c0] : List (PortOrder.Rule (edge cfb89e5388a3cf64e))).get 36 18 (by decide) (by decide) (by decide)

theorem c38a16a13687401a5 : Universal (edge c4536156cdaf0b5d2) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4536156cdaf0b5d2))).get ([cab71f00da4c8b410] : List (PortOrder.Rule (edge c4536156cdaf0b5d2))).get 38 19 (by decide) (by decide) (by decide)

theorem cb7c52671badbb470 : Universal (edge cd3343cc60ac14998) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd3343cc60ac14998))).get ([c33f4b495d87b3286] : List (PortOrder.Rule (edge cd3343cc60ac14998))).get 40 20 (by decide) (by decide) (by decide)

def cea5abb6cddcfe230 : Rule (edge cef41208a24706474) :=
  labelled_rule cef41208a24706474 c506505ea77394bb5 c33fe30fccd4eabf9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c62393677dc167818) (by decide) (by decide)

theorem ca79acec2ec9cb98f : Universal (edge c2a775bed9991a669) 13 :=
  LeafCertificates.relabel c2a775bed9991a669 cf28ef7a57fd837fe ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c50ecabe941d954c0) (by decide)

def c1d648676d48aec36 : Rule (edge c5a60a7088013fbff) :=
  labelled_rule c5a60a7088013fbff ca2d0b032840bbce3 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c1f5a2218e364319f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7f133172e5c312a2 : Universal (edge c1fb8886c07669cee) 22 :=
  combine_pieces c1fb8886c07669cee cc41115d31640a09c c54e61aeab53a860b ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c531d89ddfd732936) (by exact @c2eef11a1728237c4) (by decide) (by decide)

def c063fb42d9315d9c9 : Rule (edge c25d04055ace3cbe0) :=
  labelled_rule c25d04055ace3cbe0 c962d12b3deafe94f c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c23051b1b9177dd75) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccb26212e61d2daac : Universal (edge ce0cff8165979d50e) 10 :=
  LeafCertificates.relabel ce0cff8165979d50e c7b53e1d3e0816f4a ([1, 0, 3, 4, 5, 6, 7, 2]).get true (by decide) (by decide) (by exact @cda481977ee2ea585) (by decide)

def c53ce5f8d5e700132 : Rule (edge c9337a0ebc2a6a7e9) :=
  labelled_rule c9337a0ebc2a6a7e9 c4038fb9b25c265fd cbf9fffae2afb0fd7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cb486748d42abb954) (by decide) (by decide)

theorem cf685a89bdfd2fe0c : Universal (edge c9f8b1a303818e329) 15 :=
  by_window ([c24d659d574e92fb8, ca0be7c3b8f0a987a] : List (Rule (edge c9f8b1a303818e329))).get 15 2 5 (by decide) (by decide)

theorem c39d0b96edeb3da11 : Universal (edge c8a5a38acab8e42e0) 12 :=
  LeafCertificates.relabel c8a5a38acab8e42e0 c4058fe9fa3f5eeef ([1, 0, 2, 3, 6, 7, 8, 9, 4, 5]).get true (by decide) (by decide) (by exact @cdfbcc4dc5bc7838d) (by decide)

def c6dde32d121ceb52b : Rule (edge c4d841c24cbc14026) :=
  labelled_rule c4d841c24cbc14026 c333a878e83ea8d96 c81d5432ff34a94c6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @ca4980fadb163d9d1) (by decide) (by decide)

def ca0516708542abfc8 : Rule (edge c959c34a28b937eeb) :=
  labelled_rule c959c34a28b937eeb c333a878e83ea8d96 cfdbf03f0126e2da0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cdf631f74dcb8184a) (by decide) (by decide)

def c58f00b4ae0c17273 : Rule (edge c959c34a28b937eeb) :=
  labelled_rule c959c34a28b937eeb c506505ea77394bb5 c168bc95f445c337e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c3fef90aa119527ca) (by decide) (by decide)

theorem c8967e885553283ec : Universal (edge cf254655f82f7687a) 13 :=
  LeafCertificates.relabel cf254655f82f7687a c504016e2976c850d ([1, 3, 4, 5, 7, 8, 9, 10, 0, 2, 6]).get false (by decide) (by decide) (by exact @c33f6a052777f8ce8) (by decide)

def c14a52e13e3015fca : Rule (edge c7284821950865236) :=
  labelled_rule c7284821950865236 c506505ea77394bb5 c4a5316be1a32a5dd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c5f0157840fc418c9) (by decide) (by decide)

def cad52683d76aaece7 : Rule (edge c7d67eba4a3b8f32b) :=
  labelled_rule c7d67eba4a3b8f32b cb8e9079ee98e9cfd c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @c9bdea83d1d4faf92) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6d00d3264a0f63a6 : Rule (edge c7d67eba4a3b8f32b) :=
  labelled_rule c7d67eba4a3b8f32b c506505ea77394bb5 cae59a2b29aa35622 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cef1c77b082229974) (by decide) (by decide)

theorem c56b4d29459050a93 : Universal (edge c1a958d0a3ce75655) 16 :=
  by_window ([c0853be1fc3f94800] : List (Rule (edge c1a958d0a3ce75655))).get 16 8 0 (by decide) (by decide)

theorem c378dd8701776011e : Universal (edge c77461f94af6efb2d) 14 :=
  LeafCertificates.relabel c77461f94af6efb2d c02eb9aa4a745753a ([1, 4, 3, 5, 6, 7, 2, 0, 8, 9, 10]).get false (by decide) (by decide) (by exact @ca9a677ab2725dde1) (by decide)

def cd3fcbe4b42ce523d : Rule (edge cdd45e568a6628890) :=
  labelled_rule cdd45e568a6628890 c55c8bfdaaa21c7e9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @ced0f196d37b5187d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2b0b47c09ae0ab93 : Rule (edge cca5f3e1c1227d7de) :=
  labelled_rule cca5f3e1c1227d7de c840043ceb979309d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c08e0bb36c4357d3c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cee6b006f3fba8dba : Universal (edge ce5b1305787ee279f) 12 :=
  LeafCertificates.relabel ce5b1305787ee279f c5fe7407cc4bd797a ([8, 1, 0, 2, 3, 4, 5, 6, 7, 9]).get true (by decide) (by decide) (by exact @ca3335373f6aa1caf) (by decide)

def cd8146f05909edf5b : Rule (edge ce2e6e4157e4428ec) :=
  labelled_rule ce2e6e4157e4428ec c0508e7371d0f25e5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @c6cc4e6fa9928413d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce326a121244483a0 : Universal (edge ca2924901daf15a0b) 13 :=
  LeafCertificates.relabel ca2924901daf15a0b c4e3428bba522ac19 ([0, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c3bd25ea0f722963d) (by decide)

theorem c3a785d7b04137512 : Universal (edge c9d231e36a0aa4edd) 14 :=
  LeafCertificates.relabel c9d231e36a0aa4edd c4f20d97e2446ac26 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c9ea9b6d90dd46bc4) (by decide)

def c3a93656ad2d85c4a : Rule (edge c1dbea9024bd5feba) :=
  labelled_rule c1dbea9024bd5feba ca220933ae2530aed c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c744975b475601626) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf3802893383972f7 : Universal (edge c13d9dd1d2ea25842) 12 :=
  LeafCertificates.relabel c13d9dd1d2ea25842 c4058fe9fa3f5eeef ([4, 6, 7, 8, 9, 1, 0, 2, 3, 5]).get true (by decide) (by decide) (by exact @cdfbcc4dc5bc7838d) (by decide)

theorem cde59ea4728dbcda0 : Universal (edge c79f08f56db825979) 14 :=
  LeafCertificates.relabel c79f08f56db825979 c3c0978c043da7e9b ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @cc9982a951f5e8f16) (by decide)

noncomputable def c3ab347d6cfcd735e : PortOrder.Rule (edge c0da816f2614446fc) :=
  PortOrder.labelled c0da816f2614446fc (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c7c818ff6e40ab2a4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c7c818ff6e40ab2a4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @ca4bb292ddf1110e4) (by exact @c7227043c9b76d235))
    c6767970fe5731ad8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0da816f2614446fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c7c818ff6e40ab2a4 c506505ea77394bb5) p)) (c6767970fe5731ad8 e.1) (c6767970fe5731ad8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c972f8efb5bd67573 : PortOrder.Rule (edge cf1fd83106a3de384) :=
  PortOrder.labelled cf1fd83106a3de384 (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd ce3b4568c2f0864db c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd ce3b4568c2f0864db c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @ccd05ed773426854f) (by exact @c7227043c9b76d235))
    c58cc494547abe7dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1fd83106a3de384.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd ce3b4568c2f0864db c506505ea77394bb5) p)) (c58cc494547abe7dc e.1) (c58cc494547abe7dc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c70584067b0cafc39 : PortOrder.Rule (edge c1ad382fd3def130a) :=
  PortOrder.labelled c1ad382fd3def130a (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c2cdba9b555e4964f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c2cdba9b555e4964f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @ce8b5cccd1b4250f1) (by exact @c7227043c9b76d235))
    c288581935db1d1ff (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1ad382fd3def130a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c2cdba9b555e4964f c506505ea77394bb5) p)) (c288581935db1d1ff e.1) (c288581935db1d1ff e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9f7efe02c0383b95 : PortOrder.Rule (edge cb5fe7bd7ea2ae87a) :=
  PortOrder.labelled cb5fe7bd7ea2ae87a (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c012678cbc872b4fa c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c012678cbc872b4fa c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @cfe9dc37b31c8dbd6) (by exact @c7227043c9b76d235))
    c6767970fe5731ad8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb5fe7bd7ea2ae87a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c012678cbc872b4fa c506505ea77394bb5) p)) (c6767970fe5731ad8 e.1) (c6767970fe5731ad8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5938800d2c632ec9 : PortOrder.Rule (edge c2cc97eeb366fbed2) :=
  PortOrder.labelled c2cc97eeb366fbed2 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2cc97eeb366fbed2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c48e31d282f969c5f : PortOrder.Rule (edge cab9f4f6c9ee7b642) :=
  PortOrder.labelled cab9f4f6c9ee7b642 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cab9f4f6c9ee7b642.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c640d30b041acf76c c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c960f3b044058e2bc : PortOrder.Rule (edge c0b0de2541566d8e9) :=
  PortOrder.labelled c0b0de2541566d8e9 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0b0de2541566d8e9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c640d30b041acf76c c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c089125b85e24329d : PortOrder.Rule (edge c6cc557c23e0b9818) :=
  PortOrder.labelled c6cc557c23e0b9818 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6cc557c23e0b9818.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c640d30b041acf76c c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2e0815be84c38ba3 : PortOrder.Rule (edge c765292d38e14360f) :=
  PortOrder.labelled c765292d38e14360f (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c765292d38e14360f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c640d30b041acf76c c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd302a5b5a28c97f9 : PortOrder.Rule (edge cb0d92f0e0dbae6dc) :=
  PortOrder.labelled cb0d92f0e0dbae6dc (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb0d92f0e0dbae6dc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c640d30b041acf76c c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf447c933d625d7e9 : PortOrder.Rule (edge c7f340409e02a53e2) :=
  PortOrder.labelled c7f340409e02a53e2 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c640d30b041acf76c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f340409e02a53e2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c640d30b041acf76c c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8a23c17dd94b1951 : Universal (edge c7af98a64371cf3d7) 13 :=
  LeafCertificates.relabel c7af98a64371cf3d7 c640d30b041acf76c ([0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5]).get false (by decide) (by decide) (by exact @c3e41e9613b99454d) (by decide)

theorem c83b0876782e0f0ce : Universal (edge c87049e20ffe5183e) 19 :=
  combine_pieces c87049e20ffe5183e c7517c4eb6b9365ab c640d30b041acf76c ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @c3e41e9613b99454d) (by decide) (by decide)

theorem cf0339aa5a914773d : Universal (edge cfff6d652619225be) 20 :=
  combine_pieces cfff6d652619225be c69d8d0d152c89ee5 c640d30b041acf76c ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @c3e41e9613b99454d) (by decide) (by decide)

theorem c508c2fe935a5d4c0 : Universal (edge cf7850431cb5a4122) 21 :=
  combine_pieces cf7850431cb5a4122 c014a5221047c15a2 c640d30b041acf76c ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @c3e41e9613b99454d) (by decide) (by decide)

theorem c5e713aeb06f47d7a : Universal (edge cdad3fca2dd872f4e) 22 :=
  combine_pieces cdad3fca2dd872f4e cc41115d31640a09c c640d30b041acf76c ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c531d89ddfd732936) (by exact @c3e41e9613b99454d) (by decide) (by decide)

theorem c6fbf9411f75e602c : Universal (edge cd2cece6add24ec41) 18 :=
  combine_pieces cd2cece6add24ec41 cae44a7f27cdab4cf cca8b29a6eed2ecf1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ca6fc69eb2a5240a9) (by exact @c3d522f5f4dddcd96) (by decide) (by decide)

theorem c96962afb8facb888 : Universal (edge c3a5a1838733440be) 19 :=
  combine_pieces c3a5a1838733440be cae44a7f27cdab4cf c393d41f6ba04cf9f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    8 14 (by exact @ca6fc69eb2a5240a9) (by exact @c75549908aa47fce6) (by decide) (by decide)

def ca2aa68ffb9d6b5a8 : Rule (edge c5f1d1b975d8d5a16) :=
  labelled_rule c5f1d1b975d8d5a16 c506505ea77394bb5 ca50eb105bffc9532 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cd0d35ab428e12666) (by decide) (by decide)

theorem cc4bb58314651fbcc : Universal (edge c39876853bab3c715) 20 :=
  combine_pieces c39876853bab3c715 c7ee418bb889beef0 c640d30b041acf76c ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @cb03968306f208b9c) (by exact @c3e41e9613b99454d) (by decide) (by decide)

theorem cb0948a648d319341 : Universal (edge c773400d5fc34b9c0) 21 :=
  combine_pieces c773400d5fc34b9c0 c7f27ef9b1f26ba5f c640d30b041acf76c ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c5386fa7250073d7f) (by exact @c3e41e9613b99454d) (by decide) (by decide)

theorem c73160b3b69702cc0 : Universal (edge c1dc45bbdf80087ee) 13 :=
  LeafCertificates.relabel c1dc45bbdf80087ee c544777eb603f49ca ([1, 0, 6, 7, 8, 2, 3, 4, 5, 9, 10]).get true (by decide) (by decide) (by exact @cf4c3ab59767c35f6) (by decide)

def cbcd382f4d812782f : Rule (edge ca7164b7eb6d84c41) :=
  labelled_rule ca7164b7eb6d84c41 c333a878e83ea8d96 c5558f43bd6e26bd7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cf733e81921d71fd7) (by decide) (by decide)

noncomputable def ce8663f2f6e0a7c67 : PortOrder.Rule (edge cf1959b55a15bbc8c) :=
  PortOrder.labelled cf1959b55a15bbc8c (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 14 16 13 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    cc4f71e69052c6212 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1959b55a15bbc8c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) p)) (cc4f71e69052c6212 e.1) (cc4f71e69052c6212 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd6c72e1e597f8bd8 : PortOrder.Rule (edge cf1959b55a15bbc8c) :=
  PortOrder.labelled cf1959b55a15bbc8c (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 16 2 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    cc4f71e69052c6212 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1959b55a15bbc8c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) p)) (cc4f71e69052c6212 e.1) (cc4f71e69052c6212 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cccfe4dfe61ef7cf6 : Universal (edge c440360f56f358898) 15 :=
  LeafCertificates.relabel c440360f56f358898 c92107ef1cf38083f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c06b532f57be0067d) (by decide)

noncomputable def c9ebf651e56c89add : PortOrder.Rule (edge cf3239bdab14e41a6) :=
  PortOrder.labelled cf3239bdab14e41a6 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 15 17 13 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    c9b92f1251c3d3d22 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf3239bdab14e41a6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) p)) (c9b92f1251c3d3d22 e.1) (c9b92f1251c3d3d22 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7e83c23a1a97e401 : PortOrder.Rule (edge cf3239bdab14e41a6) :=
  PortOrder.labelled cf3239bdab14e41a6 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 17 2 15 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c3e41e9613b99454d) (by exact @c7227043c9b76d235))
    c9b92f1251c3d3d22 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf3239bdab14e41a6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c640d30b041acf76c c506505ea77394bb5) p)) (c9b92f1251c3d3d22 e.1) (c9b92f1251c3d3d22 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3458b72ebca524a7 : Universal (edge c424b7c4a104eaff2) 11 :=
  LeafCertificates.relabel c424b7c4a104eaff2 c3755ddb3152122ab ([0, 7, 6, 8, 9, 10, 3, 2, 4, 5, 1]).get false (by decide) (by decide) (by exact @cc1f78b27f3b68457) (by decide)

def c2048ab47b26db7ab : Rule (edge c18c7ad42125f47b1) :=
  labelled_rule c18c7ad42125f47b1 c506505ea77394bb5 c97f5cbd1ab1a798b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c6a032737e2d83e6e) (by decide) (by decide)

def c8288293f7f62b224 : Rule (edge c6b9ec7740ba60f85) :=
  labelled_rule c6b9ec7740ba60f85 c185cf68ced30d93e c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c12719aff2c44b713) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c798aceb5d190da3b : Rule (edge c63e595a10360995f) :=
  labelled_rule c63e595a10360995f c4af241099c47d8c1 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c22387da17f6cfda3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c99e4e09695f73b52 : Rule (edge c78488a329b20a5cb) :=
  labelled_rule c78488a329b20a5cb c6a73e9eb72af115e c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c704c4a3a7af5ca37) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c54dc7935b959ffc5 : Universal (edge c1e7c3978d49b1bc9) 20 :=
  LeafCertificates.relabel c1e7c3978d49b1bc9 c8b5f15f3ac4751ca ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17]).get false (by decide) (by decide) (by exact @c6bf1e2867ed3263c) (by decide)

theorem ca4a0b6d2c2ddb355 : Universal (edge c7dfb61e3c10a387e) 18 :=
  LeafCertificates.relabel c7dfb61e3c10a387e c10918b4a596ae95a ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c719be7855cab0c2c) (by decide)

def ce329989a41d77dc6 : Rule (edge c06e622665a2f0be5) :=
  labelled_rule c06e622665a2f0be5 c3509feff1e5cf611 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @ccb546e992f01a5c5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c79d9765aa15a8430 : Universal (edge cb591db05e63ae47b) 10 :=
  LeafCertificates.relabel cb591db05e63ae47b c7b53e1d3e0816f4a ([0, 3, 4, 5, 6, 7, 1, 2]).get true (by decide) (by decide) (by exact @cda481977ee2ea585) (by decide)

theorem c8e8a251e9d90c037 : Universal (edge cd9b8f4b99e61258a) 19 :=
  LeafCertificates.relabel cd9b8f4b99e61258a c793c3396a8458488 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c06ef38310f808acf) (by decide)

theorem c06c6c93a7d961802 : Universal (edge c14a52ca3747a9760) 20 :=
  LeafCertificates.relabel c14a52ca3747a9760 cca49c5675b4d08f4 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17]).get false (by decide) (by decide) (by exact @c3fb0b5afe852f4c2) (by decide)

theorem ca60a92320fba0902 : Universal (edge c8bd37a69484a281f) 19 :=
  LeafCertificates.relabel c8bd37a69484a281f cf8db6855c4f9470d ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c4b9255cbb5e1d060) (by decide)

theorem c2a20e31f520b2cb6 : Universal (edge c6f0e0cf6e463816b) 11 :=
  LeafCertificates.relabel c6f0e0cf6e463816b c1fac5cf12c5a8d92 ([1, 7, 6, 8, 9, 10, 3, 2, 4, 5, 0]).get true (by decide) (by decide) (by exact @c03dd21a942bd0356) (by decide)

theorem c75cb794c85292ec2 : Universal (edge c949a4b0bc11caca8) 13 :=
  LeafCertificates.relabel c949a4b0bc11caca8 c891e24f3200d51f0 ([2, 12, 8, 7, 9, 10, 11, 4, 3, 5, 6, 0, 1]).get true (by decide) (by decide) (by exact @c0a4075ecfbec152e) (by decide)

theorem c3d564b62b15804df : Universal (edge c21c455c79c3bbb20) 13 :=
  LeafCertificates.relabel c21c455c79c3bbb20 cb183037b701d486f ([0, 1, 4, 3, 5, 6, 7, 2, 8, 9]).get false (by decide) (by decide) (by exact @cb8e8a5dbc017b9da) (by decide)

theorem c1c129a9d783142ae : Universal (edge c37de5e9635024c67) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c37de5e9635024c67))).get ([c6e785160fc0e7982] : List (PortOrder.Rule (edge c37de5e9635024c67))).get 32 16 (by decide) (by decide) (by decide)

theorem c6321377c712ccc3a : Universal (edge c52233607e8685197) 17 :=
  LeafCertificates.relabel c52233607e8685197 c5a1288ef5df06020 ([0, 1, 4, 3, 5, 6, 7, 2, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c559aae6914f079d1) (by decide)

theorem c386c4020f6c6db77 : Universal (edge c252253c11f895f3a) 20 :=
  PortOrder.by_crossing ([] : List (Rule (edge c252253c11f895f3a))).get ([cad456e2ce9185709] : List (PortOrder.Rule (edge c252253c11f895f3a))).get 20 10 (by decide) (by decide) (by decide)

theorem caf1a4720be706aab : Universal (edge cd7f8bf509a7fee42) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd7f8bf509a7fee42))).get ([c4796f180cb645147] : List (PortOrder.Rule (edge cd7f8bf509a7fee42))).get 18 9 (by decide) (by decide) (by decide)

theorem cd92f6084798e7791 : Universal (edge c8dcd9d85f7e8e6e3) 17 :=
  combine_pieces c8dcd9d85f7e8e6e3 cd8785a804d0dabe5 ce7947ca6cbb01957 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @c655757d00286aecb) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem ccea2e1455c252a42 : Universal (edge cadda4da020d6e4fb) 18 :=
  LeafCertificates.relabel cadda4da020d6e4fb c764e60e81e8b8fe4 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15]).get true (by decide) (by decide) (by exact @c438172ada27d8fb8) (by decide)

theorem cd958bf4461776927 : Universal (edge c2cc087de2cdf1e23) 19 :=
  LeafCertificates.relabel c2cc087de2cdf1e23 cfe9366bcf034722d ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get true (by decide) (by decide) (by exact @c2419a22ffa961b08) (by decide)

theorem c83bcf26c54e0237c : Universal (edge c2afe9e47615bbf9d) 17 :=
  combine_pieces c2afe9e47615bbf9d c3c864695f00bc0ca ce7947ca6cbb01957 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @ce63c7b3fc3b6537e) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c02101c732d6e904e : Universal (edge cbfce3a05df5a69d3) 19 :=
  LeafCertificates.relabel cbfce3a05df5a69d3 c2e08e1a70d938f1a ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get true (by decide) (by decide) (by exact @c452da2198e46c408) (by decide)

noncomputable def c4a37ed35f1eec95a : PortOrder.Rule (edge c0f15ceead52ed383) :=
  PortOrder.labelled c0f15ceead52ed383 (PortOrder.four 0 14 3 0) (PortOrder.four 0 17 3 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests c506505ea77394bb5 caeb0457f06279445 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caeb0457f06279445 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1aa573194c3b20fe) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    cd9f5c29596103783 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0f15ceead52ed383.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caeb0457f06279445 c333a878e83ea8d96 c506505ea77394bb5) p)) (cd9f5c29596103783 e.1) (cd9f5c29596103783 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c55523743609c010c : Universal (edge c42f35a7b7d2542fb) 11 :=
  LeafCertificates.relabel c42f35a7b7d2542fb c3755ddb3152122ab ([1, 0, 7, 6, 8, 9, 10, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @cc1f78b27f3b68457) (by decide)

theorem s103pruned (j e : ℕ) (small : 12+j<22) (enough : s103coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c1c40d6ea5a7fc4c2) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf45443fe03eecaba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c5117609f2e070434) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cabb4644066951b19 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c8f2071b77791f787) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfedf74541141dc0c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c33cea38fb5d65c62) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c476e847888e5c1cd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c25fa19941667461f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdce26aa2de7acdc0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb18102e5c5f335bc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c54186c6a82a91327 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @ce6ed1398cc5a4de2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c02ad1052d6ddb8f2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c1ab5f01335bf30dd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf76d18bc537257ff (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce418031c4da1ebc0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c65075708f734b5b4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c01f2023e879df245) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c981513f4f4be01aa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cc74d106d77179957) (by omega)

def cf4f28198b200a4fc : Rule (edge c4f158a2218526207) :=
  labelled_rule c4f158a2218526207 cc635b0cd7116f252 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cb9df8149e72884e7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c902a5e9315f7c034 : Rule (edge ccbc70f940fcd3aea) :=
  labelled_rule ccbc70f940fcd3aea c25afd5e972a2ca12 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    10 0 (by exact @cf936dc8562dbc133) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5ea34e72d96f53d0 : Rule (edge ccbc70f940fcd3aea) :=
  labelled_rule ccbc70f940fcd3aea c506505ea77394bb5 cb1b26d639da9a26c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c97e2ee9b18ae86bd) (by decide) (by decide)

def cdf76f36f299cfc82 : Rule (edge c72a7c788dec16406) :=
  labelled_rule c72a7c788dec16406 ce14f99a2be0109c9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cef5de32b219bca36) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccd2eec1eb37d3226 : Universal (edge c9285e3d6ea34c4c5) 18 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9285e3d6ea34c4c5))).get ([cd1a35fdae0732f08] : List (PortOrder.Rule (edge c9285e3d6ea34c4c5))).get 18 9 (by decide) (by decide) (by decide)

def cd3837d80e131405b : Rule (edge c99c05e9b956d61de) :=
  labelled_rule c99c05e9b956d61de c506505ea77394bb5 cb328a6587e05a79d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cfe306c1dfc4bde1a) (by decide) (by decide)

theorem cd4f70616cb9972b6 : Universal (edge c044852ccd1fb52ab) 12 :=
  by_window ([c23fa3c941113dad6, c482e81e7571696be] : List (Rule (edge c044852ccd1fb52ab))).get 12 1 4 (by decide) (by decide)

theorem cf39cb4696cff1214 : Universal (edge c4b0370644c9297ca) 11 :=
  ScoreSeed.by_scores ([c993207b671ddcf6a, c2a3ba2484eb24099] : List (Rule (edge c4b0370644c9297ca))).get 11 5 5 (by decide) c545c89c4f13cb9cb

def ca08aa3e824acb792 : Rule (edge cf78f6467ac8da5c1) :=
  labelled_rule cf78f6467ac8da5c1 cd877465d9242c584 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c8563025c2a765bba) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c830c6fd82886848f : Rule (edge c7b2bc37d1ce531d8) :=
  labelled_rule c7b2bc37d1ce531d8 c706d03430b754cf3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c28fdd9e805e04b80) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cffa12d20a5659db8 : Rule (edge c1bc9241ba17828aa) :=
  labelled_rule c1bc9241ba17828aa cbedae3a802d54e8a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c4c7e1e6eac9f0b2a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0f49dec3e65318d3 : Universal (edge cf7c7848b442b5292) 15 :=
  LeafCertificates.relabel cf7c7848b442b5292 cb1e78dc5e521d4e9 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12]).get true (by decide) (by decide) (by exact @c97c00fa072aac898) (by decide)

theorem c82b2f6bcd6f05b1e : Universal (edge ce101af2fbc595c82) 13 :=
  LeafCertificates.relabel ce101af2fbc595c82 c052d6f4e540d081b ([1, 2, 4, 5, 6, 0, 8, 7, 9, 10, 3]).get true (by decide) (by decide) (by exact @ce16744db55a06610) (by decide)

def c63ec0cf612ad096d : Rule (edge c26894e04b8744ef7) :=
  labelled_rule c26894e04b8744ef7 cd1b830cbad242aab c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c86a7d59fee5e31f5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb7570cc894db1629 : Rule (edge c5c284ce6d01ebc9d) :=
  labelled_rule c5c284ce6d01ebc9d cbb98282ac63f2313 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c301a25e93d12f466) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8efb7170d4229896 : Rule (edge c12c874663d71969b) :=
  labelled_rule c12c874663d71969b c9663f3ed201ef7ce c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c8e0428d447d95f95) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7bb4d4c41489e9e4 : Rule (edge c33ebf6ed8d26fa27) :=
  labelled_rule c33ebf6ed8d26fa27 c40176e757bf1fa88 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @ce22935cc69b275d1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb6d4c2b42222e9f4 : Rule (edge cd1a17486f676406e) :=
  labelled_rule cd1a17486f676406e c3e161ba37a322aa2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c5f4c030bbec6e65c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c30aaaa308d6fe415 : Rule (edge c022ed55d371e8f4c) :=
  labelled_rule c022ed55d371e8f4c c4357798c6d17d450 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ce4c5f29dfdb013db) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c88d68a0bbc27963c : Rule (edge c5c94486b2743cac6) :=
  labelled_rule c5c94486b2743cac6 c439376c0778643ec c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c1f19f737b3b8a450) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc3144d41e1990a09 : Rule (edge c799d8e9e856c78c3) :=
  labelled_rule c799d8e9e856c78c3 c2ce5536abc9dbf88 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c3cc502c2d1be838b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c161e319cecc04683 : Universal (edge c02f0788062376cfd) 15 :=
  LeafCertificates.relabel c02f0788062376cfd ca98f18e0a2045cab ([3, 6, 7, 8, 9, 2, 1, 0, 4, 5, 10, 11]).get true (by decide) (by decide) (by exact @ccc2efcbeaed37d93) (by decide)

def ca044c28ecec3b82d : Rule (edge c480d0c1d007d91d5) :=
  labelled_rule c480d0c1d007d91d5 c3fe5b080b24bc5d5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c3c5dced1909c523b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c99094e579e677757 : Universal (edge cf10690acbf708a6f) 10 :=
  LeafCertificates.relabel cf10690acbf708a6f c794be7898d8cac03 ([4, 5, 3, 0, 1, 2, 6, 7]).get false (by decide) (by decide) (by exact @c7300c6e612ebdc9e) (by decide)

theorem c467c238a9460fdca : Universal (edge c2ab916ff4d68a2fc) 14 :=
  combine_pieces c2ab916ff4d68a2fc cd9b3cbf431da6ec2 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @c95fe70bc8ffdc513) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c4c6097407dd9b2a7 : Universal (edge c31e93160f9453beb) 11 :=
  LeafCertificates.relabel c31e93160f9453beb c1fac5cf12c5a8d92 ([0, 1, 7, 6, 8, 9, 10, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @c03dd21a942bd0356) (by decide)

def c69c3b3ed47a5517c : Rule (edge c24328592dddf3a17) :=
  labelled_rule c24328592dddf3a17 c506505ea77394bb5 cbe5b1f3b62752202 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @ce8a7bc857673aee8) (by decide) (by decide)

def cdc259801c08e2393 : Rule (edge c48fb201542e99a12) :=
  labelled_rule c48fb201542e99a12 c506505ea77394bb5 cf849afa5c5899eb0 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cfb54f6c4ce8313e4) (by decide) (by decide)

def c9230cc862e70b9b9 : Rule (edge cf9bd04bf4d18aec9) :=
  labelled_rule cf9bd04bf4d18aec9 c9515250e5913e04d c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @ca40fdd3279c1ee89) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c16fbd18fed401026 : Rule (edge caaa6dadfcdc068ae) :=
  labelled_rule caaa6dadfcdc068ae c506505ea77394bb5 cf4fe483ad889e404 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cbfd317775df511cc) (by decide) (by decide)

def c1b2bbc07dbb84f7e : Rule (edge c02a4b64662278892) :=
  labelled_rule c02a4b64662278892 c6bccaa2177a46806 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c325774ae1f0b25e4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c663b4761d5d8b211 : Rule (edge c565bf87aed9999c1) :=
  labelled_rule c565bf87aed9999c1 c506505ea77394bb5 c63f8e50ad86fc246 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c05f960d58ff4d8e0) (by decide) (by decide)

def ce9cf8877338e106d : Rule (edge c4e87b02561fa946d) :=
  labelled_rule c4e87b02561fa946d c13819a047b221c28 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @ca5ecd6471b12721d) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c025d1bc6d8805390 : Universal (edge c2404db92e640ffbb) 10 :=
  LeafCertificates.relabel c2404db92e640ffbb cbb81b0b9406bb23c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c42bdcdc8c2be8d6e) (by decide)

def c2bb74ac168c5895f : Rule (edge c19ba50e53e0d6502) :=
  labelled_rule c19ba50e53e0d6502 c506505ea77394bb5 c1ca2987786b6604a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c024e334aad052ef1) (by decide) (by decide)

def c5d59352fe7c64803 : Rule (edge ca428f25f95da1f39) :=
  labelled_rule ca428f25f95da1f39 c506505ea77394bb5 c8dbef800d219f0f2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c2638329ca749be5a) (by decide) (by decide)

theorem c4ddb98f48358c9f5 : Universal (edge c315fd6bd0c94539e) 16 :=
  by_window ([c999d898306193599] : List (Rule (edge c315fd6bd0c94539e))).get 16 0 8 (by decide) (by decide)

def cabb06a6f40f2dbe5 : Rule (edge c4dec772117dcb822) :=
  labelled_rule c4dec772117dcb822 cc7f07ccc878a7ebe c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @c467d53fc082273ea) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c2a8e4ae5b2162166 : Rule (edge cfb1a74494f0b9e09) :=
  labelled_rule cfb1a74494f0b9e09 c506505ea77394bb5 ce417894094dd3cb9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cd74d5bb28ee79c54) (by decide) (by decide)

def c0e5b34dd3e63305d : Rule (edge cc6ea79c9a9f521f0) :=
  labelled_rule cc6ea79c9a9f521f0 c506505ea77394bb5 cf9869f9eadcdbe65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @cf82e1b5b71dd1307) (by decide) (by decide)

def c2227fe51b142e09a : Rule (edge c5c61ef66b576b492) :=
  labelled_rule c5c61ef66b576b492 cdc667e37743f009c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @c3dba2d2faa9c986f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c00c9ea965fca5cd7 : Rule (edge c94c48b07caff59dc) :=
  labelled_rule c94c48b07caff59dc c506505ea77394bb5 c9b50abb9f9a6036d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c54df2e6ffcca6324) (by decide) (by decide)

theorem c4db0fdec72029441 : Universal (edge c98eee2414847b5af) 12 :=
  LeafCertificates.relabel c98eee2414847b5af c6ab0015bd0a80c81 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @c5fd3cbe875b839ce) (by decide)

def c35bb450d79f15138 : Rule (edge cf46b7c17c8303269) :=
  labelled_rule cf46b7c17c8303269 c506505ea77394bb5 c25afd5e972a2ca12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cf936dc8562dbc133) (by decide) (by decide)

def c42fe05ea40df63dc : Rule (edge cfad84ccdea60962d) :=
  labelled_rule cfad84ccdea60962d cb52c70a883d76772 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c746a9fbf62622fc0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c891f5fa23daf3e6a : Universal (edge c7712e94a87472261) 13 :=
  LeafCertificates.relabel c7712e94a87472261 c033f7108dab239b7 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10]).get true (by decide) (by decide) (by exact @cbf0e37adfb4fcdb2) (by decide)

def ca97b98dee418c3f4 : Rule (edge c8e6e14364be6a688) :=
  labelled_rule c8e6e14364be6a688 c228d98e1019a8e25 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c611fff379b163b8a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9afc777de001581a : Universal (edge c653c1f334e88b27c) 14 :=
  LeafCertificates.relabel c653c1f334e88b27c c147edd36d910d09d ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11]).get true (by decide) (by decide) (by exact @c0310d4341233cfa2) (by decide)

def cfc4f02ff238d5241 : Rule (edge c8ca2af42948029d5) :=
  labelled_rule c8ca2af42948029d5 c219a7375261c638f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c083c4ad69780ab11) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6b88bbcb48fa38d9 : Universal (edge cb363d40803c86fcd) 15 :=
  LeafCertificates.relabel cb363d40803c86fcd c4b6c4d990c2d1799 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12]).get true (by decide) (by decide) (by exact @c5ff3b5ac48af2fea) (by decide)

theorem c2fe5ce4735e43811 : Universal (edge c6ca2284e24463328) 13 :=
  LeafCertificates.relabel c6ca2284e24463328 cdb9cc232a856da6e ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10]).get true (by decide) (by decide) (by exact @cb43e51dcf9c85564) (by decide)

def c24b6915024955628 : Rule (edge c49b623fbd58a9c73) :=
  labelled_rule c49b623fbd58a9c73 c355286d945053c4f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c4e34030e721e1101) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9cb416c05ffb640a : Universal (edge c8448063aad6a3499) 14 :=
  LeafCertificates.relabel c8448063aad6a3499 ca1a571184679581a ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11]).get true (by decide) (by decide) (by exact @c84f1b17320c004e1) (by decide)

def c21454d57d78c7815 : Rule (edge c3306cf94075b5ad1) :=
  labelled_rule c3306cf94075b5ad1 cc1a88284ed572e4f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cec9c7d8a1559eae7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7ed68eb9d7fc436d : Universal (edge c03711b40bcc50297) 15 :=
  LeafCertificates.relabel c03711b40bcc50297 c1aa0eeaf19b4a1e3 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12]).get true (by decide) (by decide) (by exact @c0e6785cf748d18e9) (by decide)

def c24970c5deb2c4ccc : Rule (edge c194df2743b311738) :=
  labelled_rule c194df2743b311738 cfa99e905ae8153f6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c2ab3efc89abef4aa) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c50a25604e620167a : Universal (edge cc5081f8d1d1a5f8d) 14 :=
  LeafCertificates.relabel cc5081f8d1d1a5f8d ceca12a26d4aa77ea ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11]).get true (by decide) (by decide) (by exact @cdc5739d57b532ba4) (by decide)

def c8cffc21d87ddc79f : Rule (edge c783d251e27b01a5e) :=
  labelled_rule c783d251e27b01a5e c0020c9155d60b216 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cdb358c6b825e8c3a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6dcc4ae9dc59ba50 : Universal (edge cbc3683f714ee68e5) 15 :=
  LeafCertificates.relabel cbc3683f714ee68e5 cdd84dd692affdab1 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12]).get true (by decide) (by decide) (by exact @c2ecb2d5c599800f0) (by decide)

theorem c7869f058c28d9fe3 : Universal (edge ce24418fe3dd8e8c2) 11 :=
  LeafCertificates.relabel ce24418fe3dd8e8c2 c1fac5cf12c5a8d92 ([0, 1, 7, 6, 8, 9, 10, 3, 2, 4, 5]).get false (by decide) (by decide) (by exact @c03dd21a942bd0356) (by decide)

theorem cef477b5722de0122 : Universal (edge c2760c4fdf079f49d) 13 :=
  LeafCertificates.relabel c2760c4fdf079f49d cae77c5f32ce736ce ([5, 0, 10, 1, 2, 3, 4, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c269ef270b9f2d1d3) (by decide)

theorem cc4981e7bf4bbc449 : Universal (edge c75d238a51a406b00) 12 :=
  LeafCertificates.relabel c75d238a51a406b00 cbe5b1f3b62752202 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]).get false (by decide) (by decide) (by exact @ce8a7bc857673aee8) (by decide)

theorem c396016e9f16d9b79 : Universal (edge ca7db2b8c840dd062) 13 :=
  LeafCertificates.relabel ca7db2b8c840dd062 cf849afa5c5899eb0 ([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12]).get false (by decide) (by decide) (by exact @cfb54f6c4ce8313e4) (by decide)

theorem cd0cdd3f970a19706 : Universal (edge c22b378f948f4943e) 12 :=
  LeafCertificates.relabel c22b378f948f4943e c17c38d94fe9eee6b ([3, 2, 1, 6, 0, 7, 8, 9, 4, 5]).get false (by decide) (by decide) (by exact @c71f120b9bf2ebcb6) (by decide)

noncomputable def ca1fa44455e2ea8ab : PortOrder.Rule (edge c5a6ed46865c19d75) :=
  PortOrder.labelled c5a6ed46865c19d75 (PortOrder.four 0 11 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests c506505ea77394bb5 c3ea16248a07e8794 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c3ea16248a07e8794 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cec5b66470580bc69) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c15240a5ac7329982 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5a6ed46865c19d75.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c3ea16248a07e8794 c333a878e83ea8d96 c506505ea77394bb5) p)) (c15240a5ac7329982 e.1) (c15240a5ac7329982 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf40e975dbad512d7 : PortOrder.Rule (edge ca07930b790cdfca8) :=
  PortOrder.labelled ca07930b790cdfca8 (PortOrder.four 0 12 3 0) (PortOrder.four 0 15 3 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests c506505ea77394bb5 c74f68d1b0d3d9d1a c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c74f68d1b0d3d9d1a c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2903fbd22205670d) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c93bf619e2adb35ba (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca07930b790cdfca8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c74f68d1b0d3d9d1a c333a878e83ea8d96 c506505ea77394bb5) p)) (c93bf619e2adb35ba e.1) (c93bf619e2adb35ba e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ca9369887e91a1fc5 : Rule (edge c64b35a2cbb4170d0) :=
  labelled_rule c64b35a2cbb4170d0 c506505ea77394bb5 cd529b02a2beb92de ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c68c274176a7754f2) (by decide) (by decide)

def c98b1391a774a7950 : Rule (edge c64b35a2cbb4170d0) :=
  labelled_rule c64b35a2cbb4170d0 c6632dd6f3e22160b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 1 (by exact @cea330de1c1f4b920) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cba0d7ffa32adf79f : Rule (edge c4d11c497a41109f6) :=
  labelled_rule c4d11c497a41109f6 c506505ea77394bb5 cc6ad658a22d40bb7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cb25eb1b9f955266a) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

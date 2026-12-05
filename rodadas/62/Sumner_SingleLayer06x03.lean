import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x04
import Sumner_SingleLayer03x05
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x06
import Sumner_SingleLayer04x07
import Sumner_SingleLayer04x08
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem ca18b6039a37ef18e : Universal (edge ce3bb414ec0b095d6) 16 :=
  by_window ([c3d34df567554672c, c2273fc6620099755] : List (Rule (edge ce3bb414ec0b095d6))).get 16 0 8 (by decide) (by decide)

theorem cc821a8a39471cb24 : Universal (edge c4d9da96da7b14556) 17 :=
  combine_pieces c4d9da96da7b14556 c984fbe2bdbb875da c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 7 (by exact @c49165c70851ff5e1) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem ce9718c55c7f0c944 : Universal (edge c71aaeb726528c8a1) 19 :=
  combine_pieces c71aaeb726528c8a1 c984fbe2bdbb875da c27f045482b4c24b2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 9 (by exact @c49165c70851ff5e1) (by exact @c76806c73759d4979) (by decide) (by decide)

theorem c0ae1985331ce6ab8 : Universal (edge c10a3ce83bdd044aa) 21 :=
  combine_pieces c10a3ce83bdd044aa c984fbe2bdbb875da c34c48e5c53b21761 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 11 (by exact @c49165c70851ff5e1) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

theorem c9785ae6f9aa5afdf : Universal (edge c5a40cd72d9130194) 23 :=
  combine_pieces c5a40cd72d9130194 c984fbe2bdbb875da c96c41e37559dd2b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    15 13 (by exact @c49165c70851ff5e1) (by exact @cbc9e560ed3051062) (by decide) (by decide)

theorem c837567910d46b129 : Universal (edge c98c18cf626a1ceba) 21 :=
  LeafCertificates.relabel c98c18cf626a1ceba cb03314d57b28e51f ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @c4d4a53734c74386c) (by decide)

theorem c8db96fef4547143d : Universal (edge cffef4d1ca96a6139) 24 :=
  combine_pieces cffef4d1ca96a6139 cc75d4a35d0cdd7f6 c984fbe2bdbb875da ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 15 (by exact @c2a80cc858f0d06cc) (by exact @c49165c70851ff5e1) (by decide) (by decide)

theorem cd35f822f2a6192ab : Universal (edge c54244ea22da22bbb) 19 :=
  combine_pieces c54244ea22da22bbb c984fbe2bdbb875da c65e7cadb0bbe655b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 9 (by exact @c49165c70851ff5e1) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem c31e0007cb53299fa : Universal (edge c3321f96b89340f7b) 21 :=
  combine_pieces c3321f96b89340f7b c984fbe2bdbb875da c16c79a23bb67a484 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 11 (by exact @c49165c70851ff5e1) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem cf653677a625cc764 : Universal (edge c55ab7a1c4554cfe0) 23 :=
  combine_pieces c55ab7a1c4554cfe0 c984fbe2bdbb875da c1e9a23e9944f1979 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    15 13 (by exact @c49165c70851ff5e1) (by exact @cc1895bc35dc55235) (by decide) (by decide)

theorem c6a3ac6ac142c78a0 : Universal (edge ce587453ec2a1fa73) 21 :=
  combine_pieces ce587453ec2a1fa73 c984fbe2bdbb875da c93b14bb413803bef ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    15 11 (by exact @c49165c70851ff5e1) (by exact @ca8cc91cba6c44042) (by decide) (by decide)

theorem cce02a1b69bad27e9 : Universal (edge cc4eb69fa1f06eb2a) 17 :=
  by_window ([caf056f94a7aef32d, c20a79b3e7478890b] : List (Rule (edge cc4eb69fa1f06eb2a))).get 17 0 8 (by decide) (by decide)

theorem cfedfb27e1a725340 : Universal (edge ca02c9fdc6110fd6f) 14 :=
  ScoreSeed.by_scores ([cabf3349e3d4a32de, c7a62f8e516b54727] : List (Rule (edge ca02c9fdc6110fd6f))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge ca02c9fdc6110fd6f) (E:=edge c505d95b2a25b68a6) (by decide) c9aa8b83852cd3372 (by decide))

theorem c0ef251e41c85919d : Universal (edge c8bd991a99dbfc4cc) 26 := by
  intro V _ R law room; exact single c9af5366cc1fe37d6 R law (by change 26≤_; omega)

theorem c9f613cd9203b165b : Universal (edge c0d1c8fdaaaf87102) 15 :=
  by_window ([c3aed412392efdcd1, cd249880c738fbca1] : List (Rule (edge c0d1c8fdaaaf87102))).get 15 0 6 (by decide) (by decide)

def ca37a33b1a1be0b00 : Rule (edge c25e9ddd529900cdd) :=
  labelled_rule c25e9ddd529900cdd c3e2c7fa60d5aaeb4 ce7e21fa7b8384bbd ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    6 16 (by exact @c446cc96bbc4b7064) (by exact @c59c6e4069450d4dd) (by decide) (by decide)

def ca535ecac46ef31c3 : Rule (edge ce15ebf8e401e1bbc) :=
  labelled_rule ce15ebf8e401e1bbc c506505ea77394bb5 cb61964e59cc8436a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c78b130696c530176) (by decide) (by decide)

theorem c7af2129aca302591 : Universal (edge cbc8e57ea2375147b) 17 :=
  combine_pieces cbc8e57ea2375147b cb61964e59cc8436a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @c78b130696c530176) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c9a55e2cdd6bf1ce9 : Universal (edge c5905dfd0a9b926a3) 17 :=
  combine_pieces c5905dfd0a9b926a3 cb61964e59cc8436a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    17 2 (by exact @c78b130696c530176) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ce5f491fe85f9737e : Universal (edge c2f8758de8c8fadb9) 17 :=
  combine_pieces c2f8758de8c8fadb9 cb61964e59cc8436a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    17 3 (by exact @c78b130696c530176) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cde910f8da6c509bc : Universal (edge cb6403bcbc8d5d883) 17 :=
  combine_pieces cb6403bcbc8d5d883 cb61964e59cc8436a c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    17 4 (by exact @c78b130696c530176) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cc5e80378ede14e11 : Universal (edge c2e68e38de8f71760) 21 :=
  by_window ([c9696c6bebf33a655, cb3be3f9288e9cd24] : List (Rule (edge c2e68e38de8f71760))).get 21 2 9 (by decide) (by decide)

def c08ce969d04a09e35 : Rule (edge c1dbac9975dcf4df6) :=
  labelled_rule c1dbac9975dcf4df6 c4038fb9b25c265fd c4e580f8dd0522094 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 15 (by exact @cc08c759421f57f75) (by exact @c9675cfc6d2354ea8) (by decide) (by decide)

theorem c543a5c704e1bc025 : Universal (edge c9c33b9788a640ec9) 18 :=
  combine_pieces c9c33b9788a640ec9 c27c6bcbce48e9d66 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @c9483eb1c4381deaf) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cf3d10c4f8dceb4c7 : Universal (edge c03b96ed15ef09e00) 18 :=
  combine_pieces c03b96ed15ef09e00 c27c6bcbce48e9d66 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @c9483eb1c4381deaf) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ca0123560860aefe7 : Universal (edge c99ec888d230ca46a) 18 :=
  combine_pieces c99ec888d230ca46a c27c6bcbce48e9d66 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 3 (by exact @c9483eb1c4381deaf) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c85eb7aa913a94242 : Universal (edge c1f27896f3c66546e) 18 :=
  combine_pieces c1f27896f3c66546e c27c6bcbce48e9d66 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c9483eb1c4381deaf) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c77b249e566a637e7 : Universal (edge ccb203109642ef823) 18 :=
  combine_pieces ccb203109642ef823 c27c6bcbce48e9d66 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @c9483eb1c4381deaf) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c1f2b8ca05bd2d16b : Rule (edge c90251641c63f1fff) :=
  labelled_rule c90251641c63f1fff c506505ea77394bb5 c735be1c82506dad5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cd8c65134a85a4f7e) (by decide) (by decide)

theorem cb9408fd805576415 : Universal (edge c614ffa999f958e97) 23 :=
  by_window ([c47b61a3ebbb0e3f8, ce514b3b19ed5a92c, cd59d0c62ff592471] : List (Rule (edge c614ffa999f958e97))).get 23 3 9 (by decide) (by decide)

def c6832239b9693e2e7 : Rule (edge c818c729e5627a693) :=
  labelled_rule c818c729e5627a693 c4038fb9b25c265fd c27c6bcbce48e9d66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @c9483eb1c4381deaf) (by decide) (by decide)

theorem cf47a1f2ddafd85b2 : Universal (edge c4177c5d458b51faf) 19 :=
  LeafCertificates.relabel c4177c5d458b51faf c0e9b2fec2a2f1403 ([5, 0, 1, 2, 3, 4, 9, 10, 11, 6, 7, 8]).get true (by decide) (by decide) (by exact @cbed6814aaeb1795a) (by decide)

def cb499e5c088fc14af : Rule (edge c9103ff74a9aef38d) :=
  labelled_rule c9103ff74a9aef38d c506505ea77394bb5 c510a1c125df20bf2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c00a8e337f3549a12) (by decide) (by decide)

theorem s79r2t0 : Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true 2 0) 34 :=
  SingleCatalog.placed _ cd87d4185ba0b0138 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cef342f1598c0399f) (by decide)

def cdb2b47726670c609 : Rule (edge cfbff2dcbfdf521ea) :=
  labelled_rule cfbff2dcbfdf521ea cc484b01b03f3721b c318e866e782d32cc ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 2 (by exact @c016006dc06040beb) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c2ca1cd98a5d33949 : Rule (edge cddd13a591d45a4d1) :=
  labelled_rule cddd13a591d45a4d1 cc484b01b03f3721b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 1 (by exact @c016006dc06040beb) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c4776f07149ac0b33 : Universal (edge c33496ccab69c039a) 20 :=
  by_window ([cef5a576fb2fc0274, cf3edd6939f1b5148, c791c88371bf645c9] : List (Rule (edge c33496ccab69c039a))).get 20 1 9 (by decide) (by decide)

theorem c708a20397f63b6ec : Universal (edge cccb1c57bfd77566b) 24 :=
  by_window ([ce3b5d20ea6aff952, c7dbf1617551fd92b] : List (Rule (edge cccb1c57bfd77566b))).get 24 0 10 (by decide) (by decide)

def ce8b44a1b60b1e706 : Rule (edge c356deafa7540365f) :=
  labelled_rule c356deafa7540365f c506505ea77394bb5 c43ef8cb16fba9c3a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ce9af14fe1f9d864f) (by decide) (by decide)

def cfa48317155354ffe : Rule (edge c3775dfb929ab4b64) :=
  labelled_rule c3775dfb929ab4b64 c506505ea77394bb5 c3fe52d758516be81 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c72baf285ac9433b5) (by decide) (by decide)

theorem c171bebf9265721ad : Universal (edge cad8669f5327e49fd) 12 :=
  LeafCertificates.relabel cad8669f5327e49fd cf928ea669e1068fe ([0, 2, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @cc24390ce309d60d4) (by decide)

def cfd77fe6c19b77400 : Rule (edge cfc0dc2b48456cc91) :=
  labelled_rule cfc0dc2b48456cc91 c506505ea77394bb5 c4734fe9edf3bc4f7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c2138a73849be3a85) (by decide) (by decide)

def c5d597ed3307b7896 : Rule (edge c416120aba62e2f0e) :=
  labelled_rule c416120aba62e2f0e c506505ea77394bb5 cfb1305eea0c3e699 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c6aa145fc1bdede9f) (by decide) (by decide)

theorem c8daf71294e8333c5 : Universal (edge c82dd4dcc9d06f056) 18 :=
  combine_pieces c82dd4dcc9d06f056 cd4732f15538a08bd c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @c02c10607247e5f6a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c2cb0bad1c8c7c43e : Rule (edge ce5568b230f5978ae) :=
  labelled_rule ce5568b230f5978ae c3e2880cb09564d4b c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @cc1e4e14b2b9c7f26) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4671883acc5f296e : Rule (edge c6d05ee82252188c6) :=
  labelled_rule c6d05ee82252188c6 c333a878e83ea8d96 c1129d1da4a4826c3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c9fbd3f706386e553) (by decide) (by decide)

def cfaafc826a7c84f83 : Rule (edge c548f162bae09fa00) :=
  labelled_rule c548f162bae09fa00 c318e866e782d32cc c1129d1da4a4826c3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c9fbd3f706386e553) (by decide) (by decide)

def c56e5450827c3ee8b : Rule (edge c7f9714edd5a741f3) :=
  labelled_rule c7f9714edd5a741f3 c318e866e782d32cc ce9e02e8477938107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 15 (by exact @cdc2b1b079392c4a9) (by exact @c334e6746f6a6d68b) (by decide) (by decide)

def c016387ae3fa6e91e : Rule (edge cb9199c74ed7bbe4e) :=
  labelled_rule cb9199c74ed7bbe4e c2a02d15745388150 cc244231b3e12a8c9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @cc4de1baef3cfa3b5) (by exact @c8b045a88a506d1cb) (by decide) (by decide)

def c255c5be348ca5911 : Rule (edge cb9199c74ed7bbe4e) :=
  labelled_rule cb9199c74ed7bbe4e c4781a4657d72e7b6 ce9e02e8477938107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c334e6746f6a6d68b) (by decide) (by decide)

def ce07a7abcc1381783 : Rule (edge c7f9714edd5a741f3) :=
  labelled_rule c7f9714edd5a741f3 cb08df841ae3edc70 cc244231b3e12a8c9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @c42fa995d883ceecf) (by exact @c8b045a88a506d1cb) (by decide) (by decide)

theorem cfc3a46b0d0626b37 : Universal (edge c799d0a2e5ef17f6b) 18 :=
  by_window ([c61206d8eac8ee71d, cb276e7cab6c208af] : List (Rule (edge c799d0a2e5ef17f6b))).get 18 8 0 (by decide) (by decide)

theorem c0bc98e125a5ebe2d : Universal (edge cacab606050b6b8d0) 33 :=
  by_window ([c1a8eebd6d725d657, c452a813ee17ea7f1] : List (Rule (edge cacab606050b6b8d0))).get 33 10 0 (by decide) (by decide)

def cb83d6858d4bb5476 : Rule (edge c574004c967cab39a) :=
  labelled_rule c574004c967cab39a cc2d6dff5eb9bf7bf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c75c7935096b4ea59) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c08c949ea4b28b272 : Universal (edge c27167733e0302e56) 11 :=
  LeafCertificates.relabel c27167733e0302e56 c3e2880cb09564d4b ([0, 7, 1, 8, 9, 10, 2, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @cc1e4e14b2b9c7f26) (by decide)

theorem c541180e67abf6796 : Universal (edge cc5f3b7d1a4ea44a3) 16 :=
  by_window ([ceeb09009726b6d1d, cc7d408458272687d, ce7126dcba70c29c7] : List (Rule (edge cc5f3b7d1a4ea44a3))).get 16 6 2 (by decide) (by decide)

theorem c54a5f26d3bbe857e : Universal (edge c06d75dfb9108dd30) 12 :=
  LeafCertificates.relabel c06d75dfb9108dd30 ced01f9c9b5c59624 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c9b8a4269e72ceaf0) (by decide)

def c3632eb5440ec346d : Rule (edge cd2b5b60da6b1bfcc) :=
  labelled_rule cd2b5b60da6b1bfcc ccdb17b0323cf3539 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @ce4455a824bdaf4c4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd2bfa29d992b8bd7 : Universal (edge cfec1596b3f73adbe) 16 :=
  by_window ([c5032515f9fad4832, c937ad2b892608cd1] : List (Rule (edge cfec1596b3f73adbe))).get 16 8 0 (by decide) (by decide)

def c5176b75915740631 : Rule (edge cb5988f9443bbe1c5) :=
  labelled_rule cb5988f9443bbe1c5 c506505ea77394bb5 c0a4d70643ea5905f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd18c24b5ba598003) (by decide) (by decide)

theorem cd2b10acb6aa2e51b : Universal (edge c6ac5cea186b9644f) 18 :=
  by_window ([c9017a52ccbc81880, c00bda256d4928c89, c390fbfdfaf250f22] : List (Rule (edge c6ac5cea186b9644f))).get 18 3 4 (by decide) (by decide)

def ce7fc07e3d6f53c94 : Rule (edge c9a140e1274c6dd26) :=
  labelled_rule c9a140e1274c6dd26 c506505ea77394bb5 c07cf9900e1ed6da6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc616da4ae7e98232) (by decide) (by decide)

theorem c261000d77ce9604c : Universal (edge cfc4ba77b6cac9775) 17 :=
  by_window ([c3c7bba7b3b69ad46, c3edb7a11bf93117b] : List (Rule (edge cfc4ba77b6cac9775))).get 17 8 0 (by decide) (by decide)

def cbfa0cf79713fa4ac : Rule (edge cc982dcc94861b84f) :=
  labelled_rule cc982dcc94861b84f c333a878e83ea8d96 c3c3ae30fb5e05115 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c65e7145bf86bfe92) (by decide) (by decide)

def c12a7d78409f5a8ff : Rule (edge c46ba0d553c82d629) :=
  labelled_rule c46ba0d553c82d629 c318e866e782d32cc cae5452d5cd94775e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 17 (by exact @cdc2b1b079392c4a9) (by exact @c16f6ad1d1c33a04c) (by decide) (by decide)

theorem c4b38a6543dc6d638 : Universal (edge c17d8db8ceb1e0d70) 16 :=
  LeafCertificates.relabel c17d8db8ceb1e0d70 ce1e7bd076606f2f2 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c922e4977b9245eec) (by decide)

def cc5e81c98736c4e41 : Rule (edge c8063bc531bad3d79) :=
  labelled_rule c8063bc531bad3d79 c4781a4657d72e7b6 cae5452d5cd94775e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c16f6ad1d1c33a04c) (by decide) (by decide)

def cb0a4d154e560d877 : Rule (edge c8bf289b06060f3b0) :=
  labelled_rule c8bf289b06060f3b0 c333a878e83ea8d96 cae5452d5cd94775e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @c16f6ad1d1c33a04c) (by decide) (by decide)

def cb157f6630221d358 : Rule (edge c1616fb77f5ed3e7b) :=
  labelled_rule c1616fb77f5ed3e7b c4038fb9b25c265fd cae5452d5cd94775e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @cc08c759421f57f75) (by exact @c16f6ad1d1c33a04c) (by decide) (by decide)

def c1831ec6d8c06dd0f : Rule (edge cce76162d110a5245) :=
  labelled_rule cce76162d110a5245 c318e866e782d32cc c2732ee2ddbb536d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 19 (by exact @cdc2b1b079392c4a9) (by exact @c3fa768d2c26dbf91) (by decide) (by decide)

theorem c28e9a1560aac7d8b : Universal (edge cf85ac768a96b4fbf) 21 :=
  by_window ([c76cd89a3b2220ed2, cae81c357817c66b8] : List (Rule (edge cf85ac768a96b4fbf))).get 21 6 4 (by decide) (by decide)

theorem c02d0d1e94f770dc9 : Universal (edge c4ca207dca70fc15f) 18 :=
  LeafCertificates.relabel c4ca207dca70fc15f cbd3cc5fd6c3e5a35 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @c8889816b8a8a1394) (by decide)

def ccfdeb0edf7216ffa : Rule (edge c0315f75bec4ca159) :=
  labelled_rule c0315f75bec4ca159 c333a878e83ea8d96 c2732ee2ddbb536d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @c3fa768d2c26dbf91) (by decide) (by decide)

def cddc34a246ba4ea32 : Rule (edge c763f06495293ef3c) :=
  labelled_rule c763f06495293ef3c c4038fb9b25c265fd c2732ee2ddbb536d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 19 (by exact @cc08c759421f57f75) (by exact @c3fa768d2c26dbf91) (by decide) (by decide)

def c366c36e5665633e8 : Rule (edge c05d966740b369979) :=
  labelled_rule c05d966740b369979 c506505ea77394bb5 c623e142232f066d9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5ae8c9051b713fa6) (by decide) (by decide)

theorem c28627f8f139adb1b : Universal (edge c69ea058b3417768f) 18 :=
  combine_pieces c69ea058b3417768f c623e142232f066d9 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @c5ae8c9051b713fa6) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c35bbd8e9fbaa944b : Universal (edge cb179063272986e94) 18 :=
  combine_pieces cb179063272986e94 c623e142232f066d9 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @c5ae8c9051b713fa6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem caf47d1b68ee54205 : Universal (edge c553dbd966ce16d06) 18 :=
  combine_pieces c553dbd966ce16d06 c623e142232f066d9 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 3 (by exact @c5ae8c9051b713fa6) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cdde3f3ad805de2fa : Universal (edge c33aa539748f4953c) 18 :=
  combine_pieces c33aa539748f4953c c623e142232f066d9 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c5ae8c9051b713fa6) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c34813226b8e0ef1c : Universal (edge cfd5c3fe33321ec0a) 18 :=
  combine_pieces cfd5c3fe33321ec0a c623e142232f066d9 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @c5ae8c9051b713fa6) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c07e7db8458dd8fc2 : Rule (edge ca57ea07b358367a9) :=
  labelled_rule ca57ea07b358367a9 c4038fb9b25c265fd cd4732f15538a08bd ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @c02c10607247e5f6a) (by decide) (by decide)

def cb11012ab6adc8ff5 : Rule (edge c69b52304f0cff345) :=
  labelled_rule c69b52304f0cff345 c333a878e83ea8d96 cd4732f15538a08bd ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c02c10607247e5f6a) (by decide) (by decide)

theorem c36ae2d58b90d3a40 : Universal (edge c82bd91087f495efc) 20 :=
  by_window ([c6e46d9b87477b7a6, c0704219861470bf8, c058fcb53430e32c0] : List (Rule (edge c82bd91087f495efc))).get 20 2 8 (by decide) (by decide)

def c0abf75af98d3be5b : Rule (edge c6c325a96f8820557) :=
  labelled_rule c6c325a96f8820557 c7fa998dafe4d8c5a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c634854d4f59eedb9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c228929d32efa8a9d : Universal (edge c0ad81d9c1db4ee67) 20 :=
  combine_pieces c0ad81d9c1db4ee67 c4bbd57626deef569 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c29b432cee582281a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c6e34943957d8a9e4 : Universal (edge c9f6db4a35015d4f2) 20 :=
  combine_pieces c9f6db4a35015d4f2 c4bbd57626deef569 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 3 (by exact @c29b432cee582281a) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cf4eeb129fbf2f4c7 : Universal (edge c919af38e645d2a3c) 20 :=
  combine_pieces c919af38e645d2a3c c4bbd57626deef569 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @c29b432cee582281a) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c1256c47cb5a330bc : Universal (edge c94053e71bc65aa63) 20 :=
  combine_pieces c94053e71bc65aa63 c4bbd57626deef569 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @c29b432cee582281a) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cc7cdffb603ce8399 : Universal (edge c8a04ca76872974b7) 20 :=
  combine_pieces c8a04ca76872974b7 c4bbd57626deef569 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @c29b432cee582281a) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c1b47a34050e56295 : Universal (edge c069f4838f2c4748b) 20 :=
  combine_pieces c069f4838f2c4748b c4bbd57626deef569 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @c29b432cee582281a) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c73b056a85f5813db : Rule (edge c3ad8e16b749a1a22) :=
  labelled_rule c3ad8e16b749a1a22 ca62d18ca48b3dfa8 cc244231b3e12a8c9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @c0438b30a0b68fe7b) (by exact @c8b045a88a506d1cb) (by decide) (by decide)

theorem c3007303c69599274 : Universal (edge c20f072de787c2294) 17 :=
  by_window ([cf6429b3af786df07, c63e0cb76d7988314, ca29c1246ba792810] : List (Rule (edge c20f072de787c2294))).get 17 2 7 (by decide) (by decide)

def cdfdfd69c4f9d3ab1 : Rule (edge c1634fa3d558165f3) :=
  labelled_rule c1634fa3d558165f3 ca62d18ca48b3dfa8 ca582e3ba1e351c57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @c0438b30a0b68fe7b) (by exact @c23c2411e100f7105) (by decide) (by decide)

theorem cc92ba435d5d02fea : Universal (edge c938b42613d0b3e3c) 33 :=
  by_window ([c82af67154bbfcbc4, c1cad8efe12b8138a] : List (Rule (edge c938b42613d0b3e3c))).get 33 10 0 (by decide) (by decide)

def cf707db57bccdc0be : Rule (edge c4a5ee263803eaa85) :=
  labelled_rule c4a5ee263803eaa85 c2361d983a9978cee c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c68a315d784c79209) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c819a769b53f1f0ce : Universal (edge ca393f28653f9e2e3) 20 :=
  combine_pieces ca393f28653f9e2e3 c4bbd57626deef569 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c29b432cee582281a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem s86pruned (j e : ℕ) (small : 12+j<22) (enough : s86coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2c22269a4799bb61) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca8a6e20cab307acf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c86f72c010ce51fb9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb4dd1d5e4cd28a05 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c546b1ae4c1574b15) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc63ddac19f5e345f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca12ca74b2e49f7bd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfd7a363fcd460393 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c507126eae38abf56) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0ef60c96a8d89a5b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cfa9a6f42bdcb1982) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3409b14c308da789 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cca63c3a010be9091) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc675256f254b3068 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c6e4661a6d983709f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c55f0dae3417376b4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c658f8a6d98f84eb0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7fd229d586fe89d9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cc73b3f7b81d073b7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c16b5a1cefed35603 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cdf8ca64ff0b6efbc) (by omega)

theorem s86r0t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c68d329514013e093 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cd24087807d7ae5db) (by decide)

theorem s86r1t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c2369012c74a2687c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c77ed4f15f1500103) (by decide)

theorem s86r2t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c0fa10166b4756d80 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c03a5911ddf770f5e) (by decide)

theorem s86r3t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c8aff90cb9561b12a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c83016a8e420177e8) (by decide)

theorem s86r4t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 4 0) 37 :=
  SingleCatalog.placed _ c7e6f6fa0781e64f7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce710dc43c0944c6d) (by decide)

theorem ca52880e816db2691 : Universal (edge cd439f3a7961c5219) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd439f3a7961c5219))).get ([c03fb978ec5f3d0fa, c2ba600ad260da57c] : List (PortOrder.Rule (edge cd439f3a7961c5219))).get 39 19 (by decide) (by decide) (by decide)

theorem c65654cd724895b96 : Universal (edge cc09d1b740848fc96) 18 :=
  LeafCertificates.relabel cc09d1b740848fc96 c20cbb2dbb86454f0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c02767639024669eb) (by decide)

theorem s86r0t1 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c3fac20cd2857da25 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cb368a31374855177) (by decide)

theorem s86r1t1 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c9001163b65554bcd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c5ec0213a87ea0e3a) (by decide)

theorem s86r2t1 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 2 1) 35 :=
  SingleCatalog.placed _ c996b63a83f7b5bd8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c46a72d73c574ce71) (by decide)

theorem s86r3t1 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 3 1) 37 :=
  SingleCatalog.placed _ c7f93f00cedcd28b7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cfee9fdc7c33d0c47) (by decide)

noncomputable def c31b3dbd7e76c4ed2 : PortOrder.Rule (edge c56d12f4b9f7cd798) :=
  PortOrder.labelled c56d12f4b9f7cd798 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca56a0288a197816e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca56a0288a197816e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c46d900b3eaae8d12) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56d12f4b9f7cd798.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca56a0288a197816e c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s86r0t2 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c3e937d917ac043d6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c8c5c1eae74d57b7f) (by decide)

theorem s86r1t2 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 1 2) 35 :=
  SingleCatalog.placed _ cf180eb7177dc20cb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c493566f311850c70) (by decide)

theorem s86r2t2 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 2 2) 37 :=
  SingleCatalog.placed _ c7b84f2e014d6f55d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @ceb6725b9cc09a79f) (by decide)

theorem s86r0t3 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 0 3) 35 :=
  SingleCatalog.placed _ cb369e11fd8a0f5a8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cf3ac5487fd257c31) (by decide)

theorem c7d02b80a61df7542 : Universal (edge cce8cfb9e2c3ceaea) 21 :=
  ScoreSeed.by_scores ([c9eaa1bd47e05f670, c8cfac580d6f8e0bb] : List (Rule (edge cce8cfb9e2c3ceaea))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge cce8cfb9e2c3ceaea) (E:=edge c900540ee18b610ad) (by decide) cab3e033fdd0668f1 (by decide))

theorem s87pruned (j e : ℕ) (small : 12+j<21) (enough : s87coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cce8cfb9e2c3ceaea) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca9212ec2408238fe (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cebfb2322988153ff) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c16d6a54d0dd659f0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c307aec51c6972cb5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5c6da2d2ad64a8dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c1fc12239bf69b475) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3e7350b868ce0530 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c3b576f055541e7e4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca8307cea17aa0d38 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c9b9ed085842447c2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9fd8e17ee1379de7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cc597897d67ca6e26) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4402bd36af7b8602 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c2ead62a52ac1ecb1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8dd9a8638da9f3f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c79f7ad138c420abe) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0d28f1e893401cdf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cbc8cb75778bac99c) (by omega)

theorem s87r0t0 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 0 0) 29 :=
  SingleCatalog.placed _ ce8be5f7fffb06ba2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c74bb8a4a0f3a5368) (by decide)

theorem s87r1t0 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 1 0) 31 :=
  SingleCatalog.placed _ ca2110e15886cda13 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cea07224b7c2e33dd) (by decide)

theorem s87r2t0 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c527c793984c9d777 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ce212028d91ce6ccf) (by decide)

theorem s87r3t0 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c28025ac1b659dcc3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc80b9eea286b5739) (by decide)

theorem s87r4t0 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 4 0) 37 :=
  SingleCatalog.placed _ c26f5f9027a40fe23 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2be9fcb5cb84f86c) (by decide)

theorem c003ae383f01e6b5c : Universal (edge c5cb93853a4ca0c11) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5cb93853a4ca0c11))).get ([c25154ccdf716ad2e, cf2433ba3bb086c34] : List (PortOrder.Rule (edge c5cb93853a4ca0c11))).get 39 19 (by decide) (by decide) (by decide)

theorem s87r0t1 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c3c5ea9550dbf23f4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cd3211d12df6e0a96) (by decide)

theorem s87r1t1 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 1 1) 33 :=
  SingleCatalog.placed _ cac8d3a0c532c50e0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c8076366bdf55a3da) (by decide)

theorem s87r2t1 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 2 1) 35 :=
  SingleCatalog.placed _ c111265d0030e61ba (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c1ee006603c54c6a8) (by decide)

theorem s87r3t1 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 3 1) 37 :=
  SingleCatalog.placed _ c1d6bc48f76a5b242 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cdb653f6157d1b555) (by decide)

theorem s87r0t2 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c8e12e1415114bdf2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c3a788645486d8f24) (by decide)

theorem s87r1t2 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 1 2) 35 :=
  SingleCatalog.placed _ c8488e82867282068 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c01450d8cca6dab18) (by decide)

theorem cd656f10873c564e8 : Universal (edge c4d4e49288a009e13) 20 :=
  ScoreSeed.by_scores ([ca58790c046455ed6, c266b5016ce57f205] : List (Rule (edge c4d4e49288a009e13))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge c4d4e49288a009e13) (E:=edge cfe9db49bf4010e2e) (by decide) c5c22160f8d003c4b (by decide))

theorem c45552f500559b7c7 : Universal (edge c5f98489dcb459391) 30 :=
  LeafCertificates.relabel c5f98489dcb459391 c68d329514013e093 ([1, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4]).get false (by decide) (by decide) (by exact @cd24087807d7ae5db) (by decide)

theorem s88r0t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 0 0) 29 :=
  SingleCatalog.placed _ c9b9657bd11d4544a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cc39cd26bce8f8c7d) (by decide)

theorem s88r1t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 1 0) 31 :=
  SingleCatalog.placed _ c8bbea5ce06db6323 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c45b97de927953545) (by decide)

theorem s88r2t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 2 0) 33 :=
  SingleCatalog.placed _ c44cb41554d61ba0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c79663a94bdfc22e4) (by decide)

theorem s88r3t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 3 0) 35 :=
  SingleCatalog.placed _ c84a23b3ecdf35fd4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c496640d844b831b8) (by decide)

theorem s88r4t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 4 0) 37 :=
  SingleCatalog.placed _ c79bbf33757502abe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca230b6800088a4c6) (by decide)

theorem s88r0t1 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 0 1) 31 :=
  SingleCatalog.placed _ c717c69bd2a87f4c3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c36e995fcc233fbc7) (by decide)

theorem s88r1t1 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 1 1) 33 :=
  SingleCatalog.placed _ cad3953225d3016c8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c456435f5324748ff) (by decide)

theorem s88r2t1 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 2 1) 35 :=
  SingleCatalog.placed _ cc9860b1ed892170a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c6b35e0c81b9a84b8) (by decide)

theorem s88r0t2 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true 0 2) 33 :=
  SingleCatalog.placed _ ca56d7cab25e49437 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c4e8863be38cc6c31) (by decide)

theorem s89r0t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c9b9657bd11d4544a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cc39cd26bce8f8c7d) (by decide)

theorem s89r1t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c8bbea5ce06db6323 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c45b97de927953545) (by decide)

theorem s89r2t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c44cb41554d61ba0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c79663a94bdfc22e4) (by decide)

theorem s89r3t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c84a23b3ecdf35fd4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c496640d844b831b8) (by decide)

theorem s89r4t0 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 4 0) 37 :=
  SingleCatalog.placed _ c79bbf33757502abe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca230b6800088a4c6) (by decide)

theorem s89r0t1 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c717c69bd2a87f4c3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c36e995fcc233fbc7) (by decide)

theorem s89r1t1 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 1 1) 33 :=
  SingleCatalog.placed _ cad3953225d3016c8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c456435f5324748ff) (by decide)

theorem s89r2t1 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 2 1) 35 :=
  SingleCatalog.placed _ cc9860b1ed892170a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c6b35e0c81b9a84b8) (by decide)

theorem s89r0t2 : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true 0 2) 33 :=
  SingleCatalog.placed _ ca56d7cab25e49437 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c4e8863be38cc6c31) (by decide)

theorem cb8a4b4493769b34f : Universal (edge c1decba2427675a61) 30 :=
  LeafCertificates.relabel c1decba2427675a61 ce8be5f7fffb06ba2 ([1, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4]).get false (by decide) (by decide) (by exact @c74bb8a4a0f3a5368) (by decide)

theorem s90r0t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 0 0) 29 :=
  SingleCatalog.placed _ c45ed9493ae589c13 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4254e62c8e7aa7d0) (by decide)

theorem s90r1t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 1 0) 31 :=
  SingleCatalog.placed _ cb17fa92da806dced (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ce28d4a083182887b) (by decide)

theorem s90r2t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 2 0) 33 :=
  SingleCatalog.placed _ c9577b1f67485bab1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c6ad86eb9816848f7) (by decide)

theorem s90r3t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 3 0) 35 :=
  SingleCatalog.placed _ c0eb1498a6eba35cb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c26f2a9e861708a54) (by decide)

theorem s90r4t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 4 0) 37 :=
  SingleCatalog.placed _ ca664dc3851e85eb7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c87cded43027f2519) (by decide)

theorem s90r0t1 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 0 1) 31 :=
  SingleCatalog.placed _ ce85b601d618a7c02 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cab259154f8f07f44) (by decide)

theorem s90r1t1 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 1 1) 33 :=
  SingleCatalog.placed _ cca81f5a870448fc2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c08fbd0162b65b495) (by decide)

theorem s90r2t1 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 2 1) 35 :=
  SingleCatalog.placed _ c9fd741d1a6a52d19 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c6b48eb1962797856) (by decide)

theorem s90r0t2 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true 0 2) 33 :=
  SingleCatalog.placed _ c533b5ce9952811fa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c78a4efee12df547c) (by decide)

theorem s91r0t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c45ed9493ae589c13 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4254e62c8e7aa7d0) (by decide)

theorem s91r1t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 1 0) 31 :=
  SingleCatalog.placed _ cb17fa92da806dced (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ce28d4a083182887b) (by decide)

theorem s91r2t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c9577b1f67485bab1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c6ad86eb9816848f7) (by decide)

theorem s91r3t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c0eb1498a6eba35cb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c26f2a9e861708a54) (by decide)

theorem s91r4t0 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 4 0) 37 :=
  SingleCatalog.placed _ ca664dc3851e85eb7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c87cded43027f2519) (by decide)

theorem s91r0t1 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 0 1) 31 :=
  SingleCatalog.placed _ ce85b601d618a7c02 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cab259154f8f07f44) (by decide)

theorem s91r1t1 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 1 1) 33 :=
  SingleCatalog.placed _ cca81f5a870448fc2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c08fbd0162b65b495) (by decide)

theorem s91r2t1 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 2 1) 35 :=
  SingleCatalog.placed _ c9fd741d1a6a52d19 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c6b48eb1962797856) (by decide)

theorem s91r0t2 : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c533b5ce9952811fa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c78a4efee12df547c) (by decide)

theorem c138f0e8ff81f7d95 : Universal (edge c75c499fc93733725) 30 :=
  LeafCertificates.relabel c75c499fc93733725 c9b9657bd11d4544a ([1, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4]).get false (by decide) (by decide) (by exact @cc39cd26bce8f8c7d) (by decide)

def c2252db91aa8c6eaa : Rule (edge c57235b4da823321c) :=
  labelled_rule c57235b4da823321c ceafc0cdfee40979a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cfade8a225c0b979e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc3e77a6342ba91a4 : Rule (edge c57235b4da823321c) :=
  labelled_rule c57235b4da823321c c333a878e83ea8d96 c6ae7a28c4eb8f36d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c278a59912e614b08) (by decide) (by decide)

theorem c5e5a7d9e621b10f9 : Universal (edge cf42df33fa0b59c91) 12 :=
  LeafCertificates.relabel cf42df33fa0b59c91 c8e090634c3e3b467 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c92298e214d3ace6b) (by decide)

def c98e2c80b31f95755 : Rule (edge c29fab4c5fa56bb1d) :=
  labelled_rule c29fab4c5fa56bb1d c333a878e83ea8d96 ccc8f05f095bf158a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c1453b99e404ed0cc) (by decide) (by decide)

def c0ae1492ea96e1d67 : Rule (edge cb423c6aa7523cb8c) :=
  labelled_rule cb423c6aa7523cb8c c7dd8dcddf7435b82 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cd84b1e4de2683064) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c937965d5027b6a68 : Rule (edge cb423c6aa7523cb8c) :=
  labelled_rule cb423c6aa7523cb8c c4038fb9b25c265fd c6ae7a28c4eb8f36d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c278a59912e614b08) (by decide) (by decide)

def cf3c432cdbf2b94f1 : Rule (edge cfd5632afbfb9d2ce) :=
  labelled_rule cfd5632afbfb9d2ce cf9b9102a59d67430 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c60bf61ea33e588db) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cddb73727419030d1 : Rule (edge cfd5632afbfb9d2ce) :=
  labelled_rule cfd5632afbfb9d2ce c23c160a343dda29e c6ae7a28c4eb8f36d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c278a59912e614b08) (by decide) (by decide)

def cbb5f94cd6df1f6c8 : Rule (edge ca589154ad16f7fca) :=
  labelled_rule ca589154ad16f7fca c97b461b33dd5645e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cc6c8667b4ce0ee23) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2382b767a8552e73 : Rule (edge ca589154ad16f7fca) :=
  labelled_rule ca589154ad16f7fca c610b7f39ce6e06a1 c6ae7a28c4eb8f36d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c278a59912e614b08) (by decide) (by decide)

theorem c32efe135a991f041 : Universal (edge ce95fa183dbb63874) 20 :=
  combine_pieces ce95fa183dbb63874 c6ae7a28c4eb8f36d c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c278a59912e614b08) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c6aa97881b92e3a9c : Universal (edge cf5e2165c136d6980) 18 :=
  combine_pieces cf5e2165c136d6980 ccc8f05f095bf158a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    18 1 (by exact @c1453b99e404ed0cc) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ce2fbf03bf181a6c1 : Universal (edge c0e374b4b454f1eb2) 20 :=
  combine_pieces c0e374b4b454f1eb2 c6ae7a28c4eb8f36d c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c278a59912e614b08) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cbf3c95f213c42cc2 : Universal (edge cce6a3af7d6b093b5) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cce6a3af7d6b093b5))).get ([cc9dbd3cd3e9f0c47] : List (PortOrder.Rule (edge cce6a3af7d6b093b5))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def c5a17d944ae2c26aa : PortOrder.Rule (edge c288ebe2646a1b737) :=
  PortOrder.labelled c288ebe2646a1b737 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc3315de86a8d424e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc3315de86a8d424e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf602a8bd16e4e902) (by exact @c7227043c9b76d235))
    cf1890399f670045e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c288ebe2646a1b737.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc3315de86a8d424e c506505ea77394bb5) p)) (cf1890399f670045e e.1) (cf1890399f670045e e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c431e005359e01000 : Rule (edge c1c5ce25d967f5aef) :=
  labelled_rule c1c5ce25d967f5aef cc5c8c35e9054e345 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c4a0fb3a79819b2f9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c77aa85f4851ff758 : Rule (edge cada29c9f4a10e73f) :=
  labelled_rule cada29c9f4a10e73f c516cd51c5cc77099 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cbf8ce85f5ef5ee72) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccbd174dabdf6ab0e : Universal (edge c4a85bb0bb15543f5) 31 :=
  ScoreSeed.by_scores ([c88ca1aed084dc8ad, c546cfc07af61e8ad] : List (Rule (edge c4a85bb0bb15543f5))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c4a85bb0bb15543f5) (E:=edge ccd8d7c0d4742492a) (by decide) c3360f00ad0275a3e (by decide))

theorem cb34c5e999bfc1f1b : Universal (edge cae7dd1ba0a3e4477) 33 :=
  ScoreSeed.by_scores ([c187995411c5b00db, c3c911686228851ca, c904ee393149b8708] : List (Rule (edge cae7dd1ba0a3e4477))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge cae7dd1ba0a3e4477) (E:=edge c2cf004b205ba3db3) (by decide) cb4063c8c379ef69d (by decide))

theorem c50ba8a6f95296419 : Universal (edge c794e1505994363f7) 35 :=
  ScoreSeed.by_scores ([c747ae71af6bec94b, c7a3a5f6bb5842064, c67406817e45f5b56] : List (Rule (edge c794e1505994363f7))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c794e1505994363f7) (E:=edge c8015c4c2b756811b) (by decide) cd2c714c422086a48 (by decide))

theorem cd649c07663b568ba : Universal (edge cd62d6a5597271707) 37 :=
  ScoreSeed.by_scores ([cd2c72a07e04ff583, c278b50228315a248, c61161869da722437, c6ef25b31b68886b9] : List (Rule (edge cd62d6a5597271707))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge cd62d6a5597271707) (E:=edge c3eac62fa5a33198a) (by decide) ced83cdb422de45f2 (by decide))

def c351bf24a1d94a862 : Rule (edge c74300c364189ec18) :=
  labelled_rule c74300c364189ec18 c634e0966045fd0da c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @ca16f9d8d529cae78) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c566516ce27af60fa : Rule (edge c74300c364189ec18) :=
  labelled_rule c74300c364189ec18 c506505ea77394bb5 c371feceaa857a302 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c0f1c082bb373e1e9) (by decide) (by decide)

theorem c3cadcee5a292b264 : Universal (edge cda15b665f36b297d) 31 :=
  ScoreSeed.by_scores ([c63db35c4ce09b13b, cc261b0f7451c1724] : List (Rule (edge cda15b665f36b297d))).get 31 13 17 (by decide) cdd26934a7c660135

theorem c5c82a41c844cfb82 : Universal (edge c6eeafd37b56d834b) 33 :=
  ScoreSeed.by_scores ([cd9efa283539d2e6d, ca8bee28b8199f6ea] : List (Rule (edge c6eeafd37b56d834b))).get 33 14 19 (by decide) cb2ff475d83c8404c

theorem c64e1cf796a427a87 : Universal (edge cd78ea0cd13937b30) 35 :=
  ScoreSeed.by_scores ([cb30cc1e7b4611a82, c978e7e4616e148d9, c989659ab3bfc4840] : List (Rule (edge cd78ea0cd13937b30))).get 35 15 19 (by decide) ce20b914e6799c119

theorem ceeb67450de94f3d1 : Universal (edge ca51802697f9a225a) 37 :=
  ScoreSeed.by_scores ([c840b56085d136b1b, c021fcfc89298415f, c96584229d7d0d6c4, c69c2897b69c2f4d6] : List (Rule (edge ca51802697f9a225a))).get 37 16 19 (by decide) c680c35a98ab2388a

theorem c206ec60752a6db4d : Universal (edge ca9363562ad1e8d89) 22 :=
  combine_pieces ca9363562ad1e8d89 c9c4d29da06de647b c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @c915f7962654f40ad) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem ceba29f369a379aa3 : Universal (edge cde56b746b57b3cd5) 27 :=
  combine_pieces cde56b746b57b3cd5 c7e19e72c8d6b7248 c767e3e2cfe3bc60c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 16 (by exact @c4ea2f542128a7e6d) (by exact @c28f1205d3b3c9e32) (by decide) (by decide)

theorem c1e5c4cdafeb1d4da : Universal (edge c9d5d73e73754e76e) 33 :=
  ScoreSeed.by_scores ([c7ba7ed576814a561, cd8d7bb2775e15d31, c15e89d096e269af4] : List (Rule (edge c9d5d73e73754e76e))).get 33 14 19 (by decide) c48047b6f3dfe15b1

theorem cc2c565e6e3db508d : Universal (edge c1bb45a4bc0cbb6d6) 35 :=
  ScoreSeed.by_scores ([c461e3378714709ed, c560e93fa7b998c10, c9e0af67f28c1341b] : List (Rule (edge c1bb45a4bc0cbb6d6))).get 35 15 19 (by decide) c2b150ca4dd6b974a

theorem cc7426a053d6b21b8 : Universal (edge c4f557e47b81c57ce) 37 :=
  ScoreSeed.by_scores ([c8a298db3a9706d4a, c39f1386019482bbe, c5d3d460727f82b71, cc29f82a55275a5e4] : List (Rule (edge c4f557e47b81c57ce))).get 37 16 19 (by decide) c99a2691e494185ac

theorem c66ed80bdf92cb1a7 : Universal (edge c032c3980f29d3936) 35 :=
  ScoreSeed.by_scores ([ce04b946f5da88ffb, c89c65594f1763dac, cfa482ac98248088c] : List (Rule (edge c032c3980f29d3936))).get 35 15 19 (by decide) c348f67e5e6ee14aa

theorem s96pruned (j e : ℕ) (small : 12+j<22) (enough : s96coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2d79b75f07c5da4b) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5f1729087a8d2616 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cbe0ee765f64b51c7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2b0a4f1324de279a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf8f4db25648f1c3d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7107f9469a55b303 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @caca007dcfda2921b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca944010c12faf6c9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c8aad9ffd277ead90) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf4757520ec59d603 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c3928851ff4b6946a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd89153f104c23695 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c909f420328674859) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf0ddacf20d5f4759 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c2bfd291aae2d832b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c26abffbcea4352c8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c84f53a5f37923037) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb693ab6879200565 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ccd3efa49f2fc79e4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c30874e0d1f7d8662 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c2c0d2c11718c3155) (by omega)

theorem s96r1t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 1 0) 31 :=
  SingleCatalog.placed _ c046ff8468ba7fa7b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c543acb4cf876886d) (by decide)

def c8562b9c04999047c : Rule (edge c39e86713ef55dd93) :=
  labelled_rule c39e86713ef55dd93 c506505ea77394bb5 c7c27fa350740a1e3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cb23fac152830d95a) (by decide) (by decide)

theorem c1b500e6e94683d90 : Universal (edge cad3c344f431f66dc) 23 :=
  combine_pieces cad3c344f431f66dc c8b37cb758fec85a8 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 10 (by exact @cd4e54fbc847ad49e) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c15af35055b9b9fa4 : Universal (edge c61b31227800fdc25) 24 :=
  combine_pieces c61b31227800fdc25 c586b0029e7621768 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 10 (by exact @cc42d42c23c351769) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def cb6effb4017584dc3 : Rule (edge c7333ddd063748a21) :=
  labelled_rule c7333ddd063748a21 c7d78671ffe883682 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    23 0 (by exact @c297c0a5cd712c229) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdb287031e26ab5e6 : Universal (edge c680ae78eb4aa5273) 20 :=
  ScoreSeed.by_scores ([ced2b470561fafbe0, c4783559a5babde92, cef94bf927285af2d] : List (Rule (edge c680ae78eb4aa5273))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge c680ae78eb4aa5273) (E:=edge caa46ec0882cb3948) (by decide) c5b90c970389d70e2 (by decide))

theorem c6eb7834fe3422f9a : Universal (edge c2f610050cc7e7649) 22 :=
  combine_pieces c2f610050cc7e7649 ca3c42e4ee9e4c68c c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    18 10 (by exact @c76e0253178118827) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c2148f07b65abd2b9 : Rule (edge c6fc7e6abba4b3a41) :=
  labelled_rule c6fc7e6abba4b3a41 cccc167781f549ae8 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cab1a14a21f8f91fb) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9c5a0ac3ceeb162d : Universal (edge c49932a6d1b5613b6) 21 :=
  combine_pieces c49932a6d1b5613b6 c93f72153cb94f978 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 10 (by exact @c9c30cb994db2333e) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem cd14812e94efe2938 : Universal (edge c0b4c97aa66e029c0) 22 :=
  combine_pieces c0b4c97aa66e029c0 c6fd2eb157d4e3705 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    17 10 (by exact @c325c1b1376959eb2) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c0fe7286458e114cf : Rule (edge c2912ff79c399f5e1) :=
  labelled_rule c2912ff79c399f5e1 c93c9107ee0b39c17 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c567faecf5234a3bc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c48e32f32ac82bdb6 : Universal (edge c8af9e2d16c40ba7a) 16 :=
  LeafCertificates.relabel c8af9e2d16c40ba7a ce94d505594324843 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11]).get true (by decide) (by decide) (by exact @cf7ff53d06c7a0a8e) (by decide)

theorem c1674d40d7c57f7a8 : Universal (edge c16d34165eb312a2c) 11 :=
  LeafCertificates.relabel c16d34165eb312a2c c3db4e65cac1a506e ([9, 0, 1, 5, 6, 7, 8, 10, 2, 3, 4]).get false (by decide) (by decide) (by exact @c644d104b88d3d2b3) (by decide)

theorem caa07188a2b174d05 : Universal (edge c8a7ddaad78ab834f) 18 :=
  combine_pieces c8a7ddaad78ab834f c3d7b232177d076af c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 6 (by exact @c22f79631ead9da51) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c65008b28f2f952be : Rule (edge c5a60a7088013fbff) :=
  labelled_rule c5a60a7088013fbff c506505ea77394bb5 c78614ffae6c4f246 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cf5a9a102ce547ad7) (by decide) (by decide)

theorem c95f5e7c1e4378f7d : Universal (edge cf99d73d38cc6a54f) 24 :=
  combine_pieces cf99d73d38cc6a54f c1d35a9f83248ba6d c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 10 (by exact @cd808d95d241d717d) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c55baf820a657fcf2 : Universal (edge c25d04055ace3cbe0) 18 :=
  ScoreSeed.by_scores ([c063fb42d9315d9c9, cad54558e8234286f, cecf73f2742726994] : List (Rule (edge c25d04055ace3cbe0))).get 18 7 9 (by decide) (PortOrder.turn_middle (D:=edge c25d04055ace3cbe0) (E:=edge cc8f150c4fca6d58e) (by decide) c77b53855da0ba028 (by decide))

theorem c40cce21013d5d4be : Universal (edge c9337a0ebc2a6a7e9) 17 :=
  by_window ([c53ce5f8d5e700132, c34e09aad18f87043, c3d882d3d39ec5d8d] : List (Rule (edge c9337a0ebc2a6a7e9))).get 17 0 8 (by decide) (by decide)

def c0c038638594d3481 : Rule (edge c599a3809170943c0) :=
  labelled_rule c599a3809170943c0 cfc05b6f75dbfcd2d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c9c4550b41bfe9812) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb43008a0a0bc7dd5 : Universal (edge cc51c79cd9b6c50fd) 21 :=
  LeafCertificates.relabel cc51c79cd9b6c50fd c46210527af71971b ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @c2520423f3279299b) (by decide)

theorem cd00ec0c16a7621e7 : Universal (edge c4f1578ecf133c2c7) 14 :=
  by_window ([cc2b41903abe4a19f, c6c98dc5d85e54c4c] : List (Rule (edge c4f1578ecf133c2c7))).get 14 0 5 (by decide) (by decide)

theorem c2d3bc3313afd9cd3 : Universal (edge cde422ba49201fbb9) 28 :=
  ScoreSeed.by_scores ([c42cf291ea33cb1a2, c48f6e56bb6985425] : List (Rule (edge cde422ba49201fbb9))).get 28 13 16 (by decide) c1a0999ca70a79868

def c4acc2ce492f02346 : Rule (edge cdd45e568a6628890) :=
  labelled_rule cdd45e568a6628890 c506505ea77394bb5 c7339f6768b6e06a9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c9c618ca93160c223) (by decide) (by decide)

theorem c306876ee09de6fc6 : Universal (edge c6be0be6fd3a98dd5) 19 :=
  combine_pieces c6be0be6fd3a98dd5 cd24ad86af7d56682 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    18 8 (by exact @c91a582ccf2185d18) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c5286b5fbd43c558c : Universal (edge c4316151a2275fd65) 20 :=
  combine_pieces c4316151a2275fd65 cd26fccf04417435f ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    20 8 (by exact @cc271bc748472e3ba) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c76b0bd04fc5fa27f : Universal (edge ce1ed188c6652623d) 20 :=
  by_window ([cbaa06acc3b9757fe, ccdaa842a0ba4cf67] : List (Rule (edge ce1ed188c6652623d))).get 20 0 10 (by decide) (by decide)

def cae37b04c416ac27a : Rule (edge cb6f50941d1fe69a4) :=
  labelled_rule cb6f50941d1fe69a4 c506505ea77394bb5 c5b720621445e9aff ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cff689a5877d1abec) (by decide) (by decide)

theorem ca9edfb71f8de4e5d : Universal (edge cfa72af6dd10b3bcd) 25 :=
  by_window ([c161eef6898c298ad, cd29b795a9efcf126] : List (Rule (edge cfa72af6dd10b3bcd))).get 25 0 10 (by decide) (by decide)

def cd92d1ddee84fd12b : Rule (edge cd00582c0e7d4620c) :=
  labelled_rule cd00582c0e7d4620c cd8aae61117f317da c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    24 0 (by exact @c3075cb5bd2f62fc4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb39d2b7fd4a64154 : Universal (edge cef8fb465ea6508e7) 28 :=
  by_window ([cedf3e20f78908bf9, cbbd78630eb440a2c] : List (Rule (edge cef8fb465ea6508e7))).get 28 0 10 (by decide) (by decide)

theorem c9e76f141fc8457b3 : Universal (edge c621f1b8dec3b6b66) 17 :=
  LeafCertificates.relabel c621f1b8dec3b6b66 cf5ef1201280c0277 ([1, 0, 7, 8, 9, 10, 2, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @c02b88fb984087818) (by decide)

theorem s99r2t1 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 2 1) 36 :=
  SingleCatalog.placed _ c0da816f2614446fc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ce43508a0475e45aa) (by decide)

theorem s99r3t1 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 3 1) 38 :=
  SingleCatalog.placed _ cf1fd83106a3de384 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c77a5d3b4881240e2) (by decide)

theorem cf668a298958703a8 : Universal (edge cce6366031d6bca25) 24 :=
  by_window ([cbeeb000d79aadd80, cc6da7d2e77c58680] : List (Rule (edge cce6366031d6bca25))).get 24 0 10 (by decide) (by decide)

def c20fb23ae5d3cc904 : Rule (edge c58e4b881923a3c0f) :=
  labelled_rule c58e4b881923a3c0f c8fc51f7eb37c7936 c8c16d030c5b5eb60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @cd5e0e36a8ab218eb) (by decide) (by decide)

theorem s99r0t2 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 0 2) 33 :=
  SingleCatalog.placed _ c1ad382fd3def130a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cb25f2bb223b38a5b) (by decide)

theorem s99r1t2 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 1 2) 36 :=
  SingleCatalog.placed _ cb5fe7bd7ea2ae87a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cea04f17832a0a25f) (by decide)

theorem cc1ab615564f17299 : Universal (edge cc4a61bbe4ebe3eb4) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc4a61bbe4ebe3eb4))).get ([c6569b0a909492c96, cab10f894c419735d, c741ce1e872592de2] : List (PortOrder.Rule (edge cc4a61bbe4ebe3eb4))).get 35 17 (by decide) (by decide) (by decide)

def cc04f287ccdfad92c : Rule (edge c5b05524c1d26c663) :=
  labelled_rule c5b05524c1d26c663 c506505ea77394bb5 c43b0a7b87d4962a4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c70d9b7e2d744d1cb) (by decide) (by decide)

theorem c7be6f24834f9eb8c : Universal (edge c9c581db735729784) 18 :=
  combine_pieces c9c581db735729784 cd24ad86af7d56682 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    18 7 (by exact @c91a582ccf2185d18) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem c37b5fd47f6b2d64f : Universal (edge c960cbdab19bca88e) 20 :=
  combine_pieces c960cbdab19bca88e cd26fccf04417435f c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    20 7 (by exact @cc271bc748472e3ba) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c162d643563ebe49b : Rule (edge c225729601ed7c760) :=
  labelled_rule c225729601ed7c760 c506505ea77394bb5 cde5e325794efac0a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c89cb7a82ce7e2968) (by decide) (by decide)

def cd835a770827ac33d : Rule (edge c6267d2f7d4c90155) :=
  labelled_rule c6267d2f7d4c90155 c506505ea77394bb5 c55c2cdb3e16dc26c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c20be328c2d905278) (by decide) (by decide)

def c04b00f627fec13cf : Rule (edge ca7164b7eb6d84c41) :=
  labelled_rule ca7164b7eb6d84c41 c506505ea77394bb5 cd32369bdf4e8485a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c3e6563d47d9e86db) (by decide) (by decide)

theorem s100r1t2 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 1 2) 35 :=
  SingleCatalog.placed _ cf3239bdab14e41a6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ca164a63f053e6a3c) (by decide)

def c8aad5217dadf75b8 : Rule (edge c6b9ec7740ba60f85) :=
  labelled_rule c6b9ec7740ba60f85 c506505ea77394bb5 c5d664544a1877aac ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c170f466ab492ab91) (by decide) (by decide)

theorem c65b59d31f4913c72 : Universal (edge c111465d69408e40c) 20 :=
  combine_pieces c111465d69408e40c c18c7ad42125f47b1 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @c350e10eb3aeec71c) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cf0caea0a409b04d7 : Rule (edge c616c4a6685d55cca) :=
  labelled_rule c616c4a6685d55cca cd6440d0e73590427 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c84bf6fe08e5f0556) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0a3ad5b4ffcaacea : Universal (edge c3cbff92faff2294c) 20 :=
  combine_pieces c3cbff92faff2294c c18c7ad42125f47b1 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @c350e10eb3aeec71c) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c7df3379c1d5d2e04 : Universal (edge c534333d547ec894f) 20 :=
  combine_pieces c534333d547ec894f c18c7ad42125f47b1 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @c350e10eb3aeec71c) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c1b88c20c7aca81b4 : Universal (edge c33263925683259c4) 20 :=
  combine_pieces c33263925683259c4 c18c7ad42125f47b1 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @c350e10eb3aeec71c) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

noncomputable def cf8799478370cba28 : PortOrder.Rule (edge c6a3aa3cfc9838a58) :=
  PortOrder.labelled c6a3aa3cfc9838a58 (PortOrder.four 3 0 15 0) (PortOrder.four 3 0 18 0) (PortOrder.four 18 0 18 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 ce4b21771743e78d7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 ce4b21771743e78d7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c3ce5ad68feecf0e4) (by exact @c7227043c9b76d235))
    cee159832d74638ef (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a3aa3cfc9838a58.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 ce4b21771743e78d7 c506505ea77394bb5) p)) (cee159832d74638ef e.1) (cee159832d74638ef e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ccb0d60bd0fbf9f1c : Rule (edge c61530645729ee842) :=
  labelled_rule c61530645729ee842 c506505ea77394bb5 cbc03b142d37933b1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cacae51cc6aa99c98) (by decide) (by decide)

def caa47ca8c8c0b5207 : Rule (edge cc5097b684cf85516) :=
  labelled_rule cc5097b684cf85516 c506505ea77394bb5 c80a4234e40c62421 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c83b37cf24476a2f0) (by decide) (by decide)

def cfdd1f32e1c250670 : Rule (edge cc5097b684cf85516) :=
  labelled_rule cc5097b684cf85516 c23c160a343dda29e c18c7ad42125f47b1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c350e10eb3aeec71c) (by decide) (by decide)

def c6cc05d00482724a5 : Rule (edge cd105d2f0d67344b6) :=
  labelled_rule cd105d2f0d67344b6 c506505ea77394bb5 c93c01380878b9677 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cce8a685aca39335d) (by decide) (by decide)

def c44262cec933ad923 : Rule (edge cd105d2f0d67344b6) :=
  labelled_rule cd105d2f0d67344b6 c610b7f39ce6e06a1 c18c7ad42125f47b1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c350e10eb3aeec71c) (by decide) (by decide)

theorem c0d1da6526da9ddaa : Universal (edge ca19b96383d665791) 21 :=
  LeafCertificates.relabel ca19b96383d665791 c11c36739d7459ffe ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @c5c1327858133c184) (by decide)

def c3afdc3ced29c8bd4 : Rule (edge cb6566ede6fc7bce6) :=
  labelled_rule cb6566ede6fc7bce6 c506505ea77394bb5 c996163ca9a30cbaf ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cc38d7cac99a94123) (by decide) (by decide)

def cb5ba5ab813fe5e2a : Rule (edge cb6566ede6fc7bce6) :=
  labelled_rule cb6566ede6fc7bce6 c8fc51f7eb37c7936 c18c7ad42125f47b1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @c350e10eb3aeec71c) (by decide) (by decide)

theorem c1a6a2ce5472de078 : Universal (edge c6f780e46b019a216) 18 :=
  combine_pieces c6f780e46b019a216 c06e622665a2f0be5 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c987282bd691bbc92) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c875dc79b0d6ed234 : Rule (edge c4ea05c613a3659b7) :=
  labelled_rule c4ea05c613a3659b7 c506505ea77394bb5 c637fb9e8d4680d19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c6279fc43b9641d10) (by decide) (by decide)

theorem cebf76f5bd5381290 : Universal (edge c532375658826a401) 20 :=
  combine_pieces c532375658826a401 c18c7ad42125f47b1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c350e10eb3aeec71c) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c40857c05c3f80083 : Rule (edge c4e560e0c6bf2d824) :=
  labelled_rule c4e560e0c6bf2d824 c506505ea77394bb5 caacf784e6e086203 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @caca9eaea49e5e187) (by decide) (by decide)

def c67859c0512e67856 : Rule (edge c8318aee4427d94f3) :=
  labelled_rule c8318aee4427d94f3 c506505ea77394bb5 c6e8273286d107efb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cd5bae5973c59c8b5) (by decide) (by decide)

theorem ceec850cd9e7d64c3 : Universal (edge c775dbf312ee2f173) 20 :=
  combine_pieces c775dbf312ee2f173 c18c7ad42125f47b1 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c350e10eb3aeec71c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c9e29c38417f3764b : Universal (edge c6919b75ae73fd1f7) 30 :=
  LeafCertificates.relabel c6919b75ae73fd1f7 c49d9e6a185c8eab4 ([9, 1, 2, 3, 4, 5, 6, 7, 0, 13, 14, 15, 8, 10, 11, 12]).get false (by decide) (by decide) (by exact @c54e8b4fcd6db4e42) (by decide)

theorem c323bee0d18e0488c : Universal (edge cf2b287a211afe2d9) 16 :=
  LeafCertificates.relabel cf2b287a211afe2d9 cd7364251dd167401 ([0, 1, 4, 3, 5, 6, 7, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @cf99e9723354afafa) (by decide)

noncomputable def cab5ad03b9f756674 : PortOrder.Rule (edge cefe0bedc074e3cc4) :=
  PortOrder.labelled cefe0bedc074e3cc4 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce4b21771743e78d7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce4b21771743e78d7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3ce5ad68feecf0e4) (by exact @c7227043c9b76d235))
    c1dafea0f84230a25 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cefe0bedc074e3cc4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce4b21771743e78d7 c506505ea77394bb5) p)) (c1dafea0f84230a25 e.1) (c1dafea0f84230a25 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca07464c2636315a8 : Universal (edge c3191a74ab491a544) 22 :=
  combine_pieces c3191a74ab491a544 c84d135e71c42620f c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c6f8cefe3b582f7ee) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c21b2ed5daeed159c : Universal (edge cf777b0c73b5996f2) 22 :=
  LeafCertificates.relabel cf777b0c73b5996f2 c2bce1962b37c4ccb ([0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]).get false (by decide) (by decide) (by exact @ca718d6f2ea8f2140) (by decide)

theorem cc5d446fb4e1c517f : Universal (edge c02053c488708e79f) 29 :=
  ScoreSeed.by_scores ([c52673f4bbbada3ef, c777867bfcffdcca3] : List (Rule (edge c02053c488708e79f))).get 29 11 16 (by decide) c8171b8ea81c0dfa9

theorem c0419d7388b5dad56 : Universal (edge c9e40aba7027c6835) 31 :=
  ScoreSeed.by_scores ([c77a22a4bc1901e2e, cc8bfae9fbdd07df9] : List (Rule (edge c9e40aba7027c6835))).get 31 12 17 (by decide) c519ddc295f3a4d8b

theorem c6412e5b3dd4f74b5 : Universal (edge c4124c24d15dbdd22) 33 :=
  ScoreSeed.by_scores ([c041dc41c303457e9, c4f57a8ac9197ca26] : List (Rule (edge c4124c24d15dbdd22))).get 33 12 18 (by decide) c4768746f44c461ef

theorem s102r3t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 3 0) 36 :=
  SingleCatalog.placed _ c786ab577b7892d7b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c664c68f81b8bc7dd) (by decide)

theorem c89418061a48be853 : Universal (edge c7f7ef47229a26606) 21 :=
  LeafCertificates.relabel c7f7ef47229a26606 cee20f59a1e8eef3c ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @c54e0adc54a4ffe28) (by decide)

def c6da56840223111a2 : Rule (edge c4debc62267e4effe) :=
  labelled_rule c4debc62267e4effe cfcd3ddb8b6ecaada c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    25 0 (by exact @cb5f8b68aa44e8084) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc2558b60acefbb72 : Universal (edge c94baab687aa37077) 22 :=
  LeafCertificates.relabel c94baab687aa37077 c84d135e71c42620f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c6f8cefe3b582f7ee) (by decide)

def cfb38e201511693a9 : Rule (edge cd5e29b7ddd1e3e7e) :=
  labelled_rule cd5e29b7ddd1e3e7e c397d0be0e58b6390 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    27 0 (by exact @c4dfca463e20740d3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cda083d72176e5684 : Rule (edge cebc90d317a5d7fab) :=
  labelled_rule cebc90d317a5d7fab c54d646e50eb1bd66 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    29 0 (by exact @c7a1558e8fa69ca79) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c841d3a6277a62827 : Universal (edge caad6edc805972b47) 31 :=
  ScoreSeed.by_scores ([c1d437d852c12d59e, c15cf9497102e1b13] : List (Rule (edge caad6edc805972b47))).get 31 12 17 (by decide) c59533ae9d4b0f861

theorem c2296e9bfd3bc49df : Universal (edge ce5573e9b1f6f94d0) 33 :=
  ScoreSeed.by_scores ([cec8804a072a4aca4, c62f8264615e2ec9e] : List (Rule (edge ce5573e9b1f6f94d0))).get 33 12 18 (by decide) c0f346d185a2f2403

theorem s102r2t1 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 2 1) 36 :=
  SingleCatalog.placed _ cbd17c986f691cef1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cfc014bbd9bd04c6d) (by decide)

theorem c08360620f4c8ab18 : Universal (edge cfe9d33497d2029f6) 21 :=
  LeafCertificates.relabel cfe9d33497d2029f6 cc946a15498abf7ef ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @c05deaea857915871) (by decide)

def cd479187f8eac6c6e : Rule (edge c4d1eb038876dc3bb) :=
  labelled_rule c4d1eb038876dc3bb c6a21a7012cd0c290 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    27 0 (by exact @c31a7a55f8046d5ab) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4595b36dcbfd06eb : Universal (edge c922ed9acd3a37a6a) 33 :=
  ScoreSeed.by_scores ([c642670ae48b2923d, c413e50dd489de98f] : List (Rule (edge c922ed9acd3a37a6a))).get 33 12 18 (by decide) cd7cbf3d0f0995464

def c900b94a1f688829c : Rule (edge cff0d1f35b74e27db) :=
  labelled_rule cff0d1f35b74e27db c506505ea77394bb5 c932dbe469da7b072 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c4efa63e4d5547874) (by decide) (by decide)

theorem s103tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s103coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c4f158a2218526207))) (p:=2) (edge c1c40d6ea5a7fc4c2) {1} 3 ⟨s103labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c1c40d6ea5a7fc4c2) {1} (by exact @cc30f7b8b535f5d37)
    (by omega) (by decide) (fun h => by exact @s103pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def caa7a2f0f86b1b9ec : Rule (edge c4f158a2218526207) :=
  labelled_rule c4f158a2218526207 c506505ea77394bb5 c3de96e0445127124 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c2ad204b9302d26b3) (by decide) (by decide)

theorem c50b966517a87b9a2 : Universal (edge c99c05e9b956d61de) 20 :=
  ScoreSeed.by_scores ([cd3837d80e131405b, c830985e49a225586, c722706f7ac5f1f50] : List (Rule (edge c99c05e9b956d61de))).get 20 9 11 (by decide) c99b9f8c073ace8ca

theorem c9641290630a630dc : Universal (edge c7b2bc37d1ce531d8) 31 :=
  ScoreSeed.by_scores ([c830c6fd82886848f, cd0451c05a2adc332] : List (Rule (edge c7b2bc37d1ce531d8))).get 31 13 19 (by decide) cf823479754016511

theorem c2348f40d315ca421 : Universal (edge c0ce32d9a0da1e5e1) 22 :=
  combine_pieces c0ce32d9a0da1e5e1 cc5c7dd3f4db24012 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c23061124efa74d40) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c3c8c19bf994028bd : Rule (edge c6c34c413154117fd) :=
  labelled_rule c6c34c413154117fd c288148ee380c37fa c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cb1d6952196dafc47) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c2ec071a114edc78c : PortOrder.Rule (edge c6c34c413154117fd) :=
  PortOrder.labelled c6c34c413154117fd (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 18 0) (PortOrder.four 0 19 18 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c37987247e51d93c6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c37987247e51d93c6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5d0491a5873406bb) (by exact @c7227043c9b76d235))
    c4727519b265f15b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6c34c413154117fd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c37987247e51d93c6 c506505ea77394bb5) p)) (c4727519b265f15b7 e.1) (c4727519b265f15b7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cbea04fb4b14fcdc8 : Universal (edge c5786da4ce3799f8e) 22 :=
  combine_pieces c5786da4ce3799f8e c1faef476412cef0d cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @c2a2edc2106d43130) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem c127218f18a8302b2 : Universal (edge c7d02e1e1eabbd847) 19 :=
  combine_pieces c7d02e1e1eabbd847 c1faef476412cef0d cae44a7f27cdab4cf ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 8 (by exact @c2a2edc2106d43130) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

theorem ce2a954684a689a4f : Universal (edge c3db6b6dee3ad21ea) 19 :=
  ScoreSeed.by_scores ([c1c09f131d388aa43, ca5b97de836a1680c, c7c467ccb4da421b8] : List (Rule (edge c3db6b6dee3ad21ea))).get 19 8 11 (by decide) ca9da1de5e8e89b41

theorem c9eb0e7463992c521 : Universal (edge c5c284ce6d01ebc9d) 31 :=
  ScoreSeed.by_scores ([cb7570cc894db1629, cc9e8e0287cc072f9] : List (Rule (edge c5c284ce6d01ebc9d))).get 31 13 18 (by decide) c01e69725769f1c48

theorem c1e277d4e02e8df68 : Universal (edge c33ebf6ed8d26fa27) 22 :=
  by_window ([c7bb4d4c41489e9e4, c13cac0982ba5af2c] : List (Rule (edge c33ebf6ed8d26fa27))).get 22 11 0 (by decide) (by decide)

def ca42cfacf12982f15 : Rule (edge c7012271704411f93) :=
  labelled_rule c7012271704411f93 caebd872bfb4a5123 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c54f8f3f37a06117b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c89ed2891dc57d93b : Rule (edge c5c42811329a4e7a3) :=
  labelled_rule c5c42811329a4e7a3 cf48dd4b992d5b784 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c73880714bd8f4097) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c12b44061f22b90ea : Universal (edge ca1fcdb857dfc9e5b) 18 :=
  LeafCertificates.relabel ca1fcdb857dfc9e5b c7e19e72c8d6b7248 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c4ea2f542128a7e6d) (by decide)

theorem c8e87537ba13678c3 : Universal (edge c022ed55d371e8f4c) 31 :=
  ScoreSeed.by_scores ([c30aaaa308d6fe415, c9a58864c24dcc489] : List (Rule (edge c022ed55d371e8f4c))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c022ed55d371e8f4c) (E:=edge ccc0385259c18dbe2) (by decide) c1ac4844b22ac272b (by decide))

def cef8c8cfd4da7140e : Rule (edge c799d8e9e856c78c3) :=
  labelled_rule c799d8e9e856c78c3 c506505ea77394bb5 c480d0c1d007d91d5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c14d988cc3eda223e) (by decide) (by decide)

def c35af6434b2881898 : Rule (edge c01584f1fd4c683eb) :=
  labelled_rule c01584f1fd4c683eb c6e1f50c0c8021f27 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cbfc57b41f3c6495a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c76bcd2e32d2143fa : Rule (edge c95f389e3dcbdc900) :=
  labelled_rule c95f389e3dcbdc900 c635941a09b17e86b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @c011572202b525efb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c62893980ea72b952 : Rule (edge c284a3ebc60b126da) :=
  labelled_rule c284a3ebc60b126da c2d5e260b88203d93 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c664703e3f9d711b2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c00b85fcd1260b905 : Rule (edge ce494e17bbd861b2e) :=
  labelled_rule ce494e17bbd861b2e cf0c4a0d40ff6b4f4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c9a903dc6ed613b63) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7cc6b3d47ce436b0 : Rule (edge ce494e17bbd861b2e) :=
  labelled_rule ce494e17bbd861b2e c506505ea77394bb5 ce42b50fba9edf8a4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce17cc90de58af10a) (by decide) (by decide)

def c953a2ae2611f5383 : Rule (edge c23c26e447ae3a9fb) :=
  labelled_rule c23c26e447ae3a9fb c67887ef5e16cca23 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @cf219a87bdf6a8a30) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7da2e60956ffa741 : Rule (edge c514858d3d2ea89de) :=
  labelled_rule c514858d3d2ea89de c5709093be10f1a76 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c347e2379a80ea398) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca75df9495e57c4f1 : Rule (edge c02a4b64662278892) :=
  labelled_rule c02a4b64662278892 c506505ea77394bb5 ca3f7b24fd1a9d5ea ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc77e6926de520022) (by decide) (by decide)

theorem c90b7f1c144147572 : Universal (edge cd5c13f35ad128b7e) 18 :=
  LeafCertificates.relabel cd5c13f35ad128b7e c58f0c7f8e8ba9d4c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c5e299d77bd77c2b5) (by decide)

def cfd077074b1ef46e0 : Rule (edge c4e87b02561fa946d) :=
  labelled_rule c4e87b02561fa946d c506505ea77394bb5 cdbd14a52eb55284c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c5d26c20d5c811ea4) (by decide) (by decide)

def c7fbce4a33334a4be : Rule (edge c4e87b02561fa946d) :=
  labelled_rule c4e87b02561fa946d cd99b7cc57982d1c7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 0 (by exact @c499761b34cac73d2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1a275b405df34c2f : Rule (edge c4efce6a3164c1c0c) :=
  labelled_rule c4efce6a3164c1c0c c506505ea77394bb5 c99d961a36c6eb420 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c0d5ba8a517fbab03) (by decide) (by decide)

def c6d17659378f3ea0a : Rule (edge c4dec772117dcb822) :=
  labelled_rule c4dec772117dcb822 c506505ea77394bb5 ccf60ce1774fbfb39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c78e1958f8b90c3f6) (by decide) (by decide)

noncomputable def cc319a95541a0ecf3 : PortOrder.Rule (edge c9a8cc99f2405e498) :=
  PortOrder.labelled c9a8cc99f2405e498 (PortOrder.four 0 14 4 0) (PortOrder.four 0 18 6 0) (PortOrder.four 0 18 20 0)
    (PortOrder.forests c506505ea77394bb5 c22d66dc855f3aad5 c3e2c7fa60d5aaeb4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c22d66dc855f3aad5 c3e2c7fa60d5aaeb4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca723653b82883865) (by exact @c446cc96bbc4b7064) (by exact @c7227043c9b76d235))
    cf73661ea5fa01541 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9a8cc99f2405e498.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c22d66dc855f3aad5 c3e2c7fa60d5aaeb4 c506505ea77394bb5) p)) (cf73661ea5fa01541 e.1) (cf73661ea5fa01541 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c24ebd780c4944fa2 : Rule (edge c5c61ef66b576b492) :=
  labelled_rule c5c61ef66b576b492 c506505ea77394bb5 c590fb2364f67f611 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c4ba4facca94f3dc8) (by decide) (by decide)

theorem c5337aca44429aecf : Universal (edge cf46b7c17c8303269) 17 :=
  ScoreSeed.by_scores ([c35bb450d79f15138, c8b825f35e6d6a787, c32b929791d6947d3, cf811b01bba42d475] : List (Rule (edge cf46b7c17c8303269))).get 17 8 8 (by decide) ce33343c65e43c35a

theorem c4beb3202476f94e2 : Universal (edge c39df74e0fe85f246) 18 :=
  by_window ([c928df9815f77970f, c4a5cfcf7fade3c86] : List (Rule (edge c39df74e0fe85f246))).get 18 9 0 (by decide) (by decide)

theorem cae35d53662227eab : Universal (edge c76d190413aca9a2b) 19 :=
  by_window ([c197389142e029177, c3f810ee80e755358] : List (Rule (edge c76d190413aca9a2b))).get 19 9 0 (by decide) (by decide)

theorem c3cd1fd2543e47c9c : Universal (edge c1cc88ec601289579) 21 :=
  by_window ([cb8058452e3035db5, cbffd52b76ba90346] : List (Rule (edge c1cc88ec601289579))).get 21 9 0 (by decide) (by decide)

def c2df86648bcfb595d : Rule (edge c1954baa44a2837a8) :=
  labelled_rule c1954baa44a2837a8 c2faba3bb35ebd5a5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c2a22c9a7a84ef32b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd45f13c7e08e6054 : Rule (edge c2c154d1c8dd9e25d) :=
  labelled_rule c2c154d1c8dd9e25d c41fd0d03040b58ee c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c838ce152fae1dc92) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c420f73cc4f767976 : Rule (edge c8c249bc23dba19d9) :=
  labelled_rule c8c249bc23dba19d9 cb07595168dd040da c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 3 (by exact @cc713faae75d2761c) (by exact @c23283b870e88006f) (by decide) (by decide)

def c25428ffb19ec13fb : Rule (edge c62691fb7cfff4c09) :=
  labelled_rule c62691fb7cfff4c09 cb07595168dd040da c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3)]).get
    9 4 (by exact @cc713faae75d2761c) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c2ef2c26729c7a80d : Rule (edge c63bba2ab24c27fa2) :=
  labelled_rule c63bba2ab24c27fa2 cb07595168dd040da c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4)]).get
    9 5 (by exact @cc713faae75d2761c) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c044d7f2451c0860f : Rule (edge cb4ff5f49a4ae409b) :=
  labelled_rule cb4ff5f49a4ae409b cbdbae170d634071c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c387177982c0aa9bf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf937a66637cebbf9 : Rule (edge c42d07ade6e9c2266) :=
  labelled_rule c42d07ade6e9c2266 cb07595168dd040da c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    9 6 (by exact @cc713faae75d2761c) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cc4acac456f6a3488 : Rule (edge c42d07ade6e9c2266) :=
  labelled_rule c42d07ade6e9c2266 ced9f05ca79602c51 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c67ed3701f8c7fc1a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c17d4da874ca28e62 : Universal (edge cdfd05e15f387d14f) 9 :=
  LeafCertificates.relabel cdfd05e15f387d14f c0dfa17f12ad8648a ([1, 2, 3, 6, 0, 7, 8, 4, 5]).get false (by decide) (by decide) (by exact @c6da8471323b51d3a) (by decide)

noncomputable def c62cccccf9cb113e5 : PortOrder.Rule (edge c5e825d7e4d67023f) :=
  PortOrder.labelled c5e825d7e4d67023f (PortOrder.four 0 13 3 0) (PortOrder.four 0 16 3 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests c506505ea77394bb5 cfef99481112114c4 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cfef99481112114c4 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c252b5a87515b08fa) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    cd9466a15fbd67b58 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5e825d7e4d67023f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cfef99481112114c4 c333a878e83ea8d96 c506505ea77394bb5) p)) (cd9466a15fbd67b58 e.1) (cd9466a15fbd67b58 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c691deafb8e501629 : Universal (edge cd144061d9712e90b) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd144061d9712e90b))).get ([c00f741e3f8e27f11] : List (PortOrder.Rule (edge cd144061d9712e90b))).get 36 18 (by decide) (by decide) (by decide)

noncomputable def cd8c2ced4f8d5265c : PortOrder.Rule (edge cea6ad4374990c401) :=
  PortOrder.labelled cea6ad4374990c401 (PortOrder.four 0 15 3 0) (PortOrder.four 0 18 3 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c4b0a37798690f464 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4b0a37798690f464 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1c71102306e87e86) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c188b708731f031de (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cea6ad4374990c401.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4b0a37798690f464 c333a878e83ea8d96 c506505ea77394bb5) p)) (c188b708731f031de e.1) (c188b708731f031de e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c5afa8f0985d607da : Universal (edge c64b35a2cbb4170d0) 29 :=
  ScoreSeed.by_scores ([ca9369887e91a1fc5, c98b1391a774a7950, cf1bf0add0529569a] : List (Rule (edge c64b35a2cbb4170d0))).get 29 12 14 (by decide) ca37a64591b2b7b97

def c001cf19eebeecc2d : Rule (edge c56a6e71f0eecb950) :=
  labelled_rule c56a6e71f0eecb950 c1c278db36156c4b9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c0d30c04e4cd4f338) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c085a0c15c84cfae4 : Universal (edge c9121295efa35d0fa) 18 :=
  LeafCertificates.relabel c9121295efa35d0fa c4bcf9a234612eba6 ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @cabf5cbd2a3104534) (by decide)

def ca0769439d5482e04 : Rule (edge c3d23cf66df92ad67) :=
  labelled_rule c3d23cf66df92ad67 c4781a4657d72e7b6 c8543cd10ef8ee438 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @cbd93e0b3f1aedacf) (by decide) (by decide)

theorem cf1d32556936ae0ec : Universal (edge c3c88f96167126a36) 20 :=
  LeafCertificates.relabel c3c88f96167126a36 c228c78de7af7aa03 ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11]).get false (by decide) (by decide) (by exact @c98aca92ac0aad828) (by decide)

def c35fcb86cce1895f4 : Rule (edge c9ae237a00434e3ce) :=
  labelled_rule c9ae237a00434e3ce c4781a4657d72e7b6 c89c9541de68494db ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @ce6bc872f196329a3) (by decide) (by decide)

def cee42fed291def674 : Rule (edge c12e318004844fdfa) :=
  labelled_rule c12e318004844fdfa c506505ea77394bb5 c89c9541de68494db ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce6bc872f196329a3) (by decide) (by decide)

noncomputable def cea83af12a754cd2d : PortOrder.Rule (edge c9e5d9eadb8bd1cae) :=
  PortOrder.labelled c9e5d9eadb8bd1cae (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c37987247e51d93c6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c37987247e51d93c6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5d0491a5873406bb) (by exact @c7227043c9b76d235))
    c4727519b265f15b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9e5d9eadb8bd1cae.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c37987247e51d93c6 c506505ea77394bb5) p)) (c4727519b265f15b7 e.1) (c4727519b265f15b7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cc6e6cd6c67f86f3b : Universal (edge c7b313187356a2e38) 22 :=
  combine_pieces c7b313187356a2e38 c1faef476412cef0d c371e9bae887f7830 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @c2a2edc2106d43130) (by exact @c3f063347db3f83ef) (by decide) (by decide)

theorem cd78462ca8af6a3ea : Universal (edge c9fe7af279979e4ac) 21 :=
  LeafCertificates.relabel c9fe7af279979e4ac c051198d31f39f185 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c47cdbd7d0458cf87) (by decide)

def c40e720a3aeaace0a : Rule (edge c178cf110de70707b) :=
  labelled_rule c178cf110de70707b ce9b335364952b9b8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cf3a700210a8a7278) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c63290fadca1d0c80 : Universal (edge c19f46590ed0e3f09) 18 :=
  LeafCertificates.relabel c19f46590ed0e3f09 c18463b402d3ecefa ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11]).get false (by decide) (by decide) (by exact @cf0e8b777ba43b6ca) (by decide)

def c588931cb4f1047ee : Rule (edge c897fe11705762e49) :=
  labelled_rule c897fe11705762e49 c4781a4657d72e7b6 c6e0d1b0d2e0b5b17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @ccf279d342cc1a417) (by decide) (by decide)

def c9c8041c5f67ab1b2 : Rule (edge c0ae2db9b27b12abb) :=
  labelled_rule c0ae2db9b27b12abb c4781a4657d72e7b6 c1fccdc0b9a35f7d9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 21 (by exact @cd06fbaed28e3fe49) (by exact @cfd5eb7714aba5924) (by decide) (by decide)

theorem c2b96151a0144730e : Universal (edge c5e78e6e7f63af63b) 22 :=
  LeafCertificates.relabel c5e78e6e7f63af63b c8352684c304e1816 ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13]).get false (by decide) (by decide) (by exact @c6ff987ebf1ce9c92) (by decide)

theorem cd4167844366c6841 : Universal (edge ca68fe9016f97bd60) 21 :=
  LeafCertificates.relabel ca68fe9016f97bd60 cbdbae170d634071c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @c387177982c0aa9bf) (by decide)

def ce569261e5f086220 : Rule (edge ceaa33dc9d58064fd) :=
  labelled_rule ceaa33dc9d58064fd c4781a4657d72e7b6 c67c6780c5ce72826 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @cabbe1fb01057c37d) (by decide) (by decide)

theorem s106tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s106coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge cb61b00cc9eb67493))) (p:=2) (edge c2bace745ad1049ea) {1} 3 ⟨s106labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c2bace745ad1049ea) {1} (by exact @c889388a428aabbc2)
    (by omega) (by decide) (fun h => by exact @s106pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem ce8284682b9f42641 : Universal (edge c11da3c342c51921d) 16 :=
  LeafCertificates.relabel c11da3c342c51921d c5d664544a1877aac ([1, 0, 11, 12, 13, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c170f466ab492ab91) (by decide)

theorem c086d56186ef6cc4d : Universal (edge ca6f4fe42c082c9cd) 17 :=
  combine_pieces ca6f4fe42c082c9cd c3985d3a73448cb44 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @cd3e8570c9ea8995a) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c7539c5f408dff13d : Universal (edge c16d8be526e50974d) 18 :=
  combine_pieces c16d8be526e50974d cc8927eee46669040 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c735c7ee9663e996a) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c8d89a92a5a20d24b : Universal (edge cc6542e256ccf4223) 19 :=
  combine_pieces cc6542e256ccf4223 ce5d950cbcc79f4cf c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 6 (by exact @c71f3c11aefcbcd3f) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem cb27704fb8d04b9a1 : Universal (edge c546f06705d65fce9) 21 :=
  combine_pieces c546f06705d65fce9 cc41363786ce8c3c1 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @cc9490f0adb399598) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c37f6003df2dd85b0 : Universal (edge c65ac1fbde5212c2f) 21 :=
  LeafCertificates.relabel c65ac1fbde5212c2f c288148ee380c37fa ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @cb1d6952196dafc47) (by decide)

def c91dff288501ececf : Rule (edge c2b10106cd987f30d) :=
  labelled_rule c2b10106cd987f30d c369cea030abf2879 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c4736e10199c4a647) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccecacbe6d3ed302e : Universal (edge c6937884a43936b10) 20 :=
  LeafCertificates.relabel c6937884a43936b10 c2bace745ad1049ea ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c889388a428aabbc2) (by decide)

def c12b292391c9608ec : Rule (edge ca13255be86a05391) :=
  labelled_rule ca13255be86a05391 c770fcd0edd68677b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c2826579165857c31) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c46b47772343844d2 : Rule (edge ca13255be86a05391) :=
  labelled_rule ca13255be86a05391 c4781a4657d72e7b6 c387aed174a93e167 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c4d891f36d1d1ab5b) (by decide) (by decide)

theorem c8bc8971256d248cf : Universal (edge c7344b29d2c41a2e5) 18 :=
  combine_pieces c7344b29d2c41a2e5 c3f9a7c5d5538be6b c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c82234b85030c2693) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c461f749311ed18bf : Rule (edge cb9a8957b411afdaf) :=
  labelled_rule cb9a8957b411afdaf c506505ea77394bb5 c6d26b5aad96e8022 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9c1f06897d517f07) (by decide) (by decide)

theorem c6a67445a105165e9 : Universal (edge c61dd1ed9f2ebb37b) 20 :=
  combine_pieces c61dd1ed9f2ebb37b c1b67a21005ab58bd c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @cecc254bdd4e4b7c1) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cc3f304ce8e0ec743 : Rule (edge c53bbd57c0fe3a80e) :=
  labelled_rule c53bbd57c0fe3a80e c506505ea77394bb5 cd2261e1714772089 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cb53c9ada43bc1a3e) (by decide) (by decide)

theorem ce642308bd1999bf5 : Universal (edge cb6e597e953746753) 20 :=
  ScoreSeed.by_scores ([c3143f090d2404280, cc71caf1e73546b0a, cbdec16530720a4f9] : List (Rule (edge cb6e597e953746753))).get 20 9 11 (by decide) c54ca0b90f07bc171

def cb5008af5c5fa7f05 : Rule (edge ca7709a376128da87) :=
  labelled_rule ca7709a376128da87 c506505ea77394bb5 ce2c662283fe86cce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @ca25328c754575b46) (by decide) (by decide)

theorem c3bd09559a406c71b : Universal (edge cc563efbdd6a6489d) 19 :=
  combine_pieces cc563efbdd6a6489d cc0b1c601cf38193e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 6 (by exact @c3cc6922e8d618e87) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem ce48b361e43889606 : Universal (edge ce2e373aa10311060) 20 :=
  by_window ([cff527cea36f1d438, c648df1936984fe8c] : List (Rule (edge ce2e373aa10311060))).get 20 1 9 (by decide) (by decide)

theorem c57731114b7bd23eb : Universal (edge c5b760c13eac32786) 15 :=
  LeafCertificates.relabel c5b760c13eac32786 c82b7407b93019569 ([8, 4, 5, 6, 7, 0, 1, 2, 3, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @cf48283a960f82dd3) (by decide)

theorem c052ebfc00b0b1c8e : Universal (edge c8de9c400c641a666) 16 :=
  LeafCertificates.relabel c8de9c400c641a666 cfb822fd9407456a5 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c145ed83be27a039a) (by decide)

theorem cb220e4ced1eb3141 : Universal (edge c0755facb572804fa) 19 :=
  by_window ([cc8e6b8bc6f1de621, cce88ee528d01ba48] : List (Rule (edge c0755facb572804fa))).get 19 1 9 (by decide) (by decide)

theorem cab581ec4ab1c0b29 : Universal (edge c55ba77bde28755d0) 18 :=
  ScoreSeed.by_scores ([c49005f75f1a3fb8f, c95bf6aec53f74c46, c5053672ebe98296d] : List (Rule (edge c55ba77bde28755d0))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge c55ba77bde28755d0) (E:=edge cc1eb09c2eaf24d61) (by decide) cb15b2860ad8d2c34 (by decide))

def cd8dbec7acaf301b7 : Rule (edge cb0d6459fdaad2512) :=
  labelled_rule cb0d6459fdaad2512 c4781a4657d72e7b6 cfd432e821b5ca586 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @cc4f305da0d4428e3) (by decide) (by decide)

def c43c0d958df258d86 : Rule (edge c58ae9fab723a4f9f) :=
  labelled_rule c58ae9fab723a4f9f c506505ea77394bb5 c009fc292f86cd94e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c955c7d7dfd6b8091) (by decide) (by decide)

theorem c58337e02ffb9d217 : Universal (edge c4d38ca1816de3c07) 18 :=
  combine_pieces c4d38ca1816de3c07 cd24ad86af7d56682 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c91a582ccf2185d18) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c86bd8b82e0eea7b8 : Rule (edge c99dc6abe2628af2e) :=
  labelled_rule c99dc6abe2628af2e c506505ea77394bb5 c70410c251e0f8a57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c77f2cc9dbcb96199) (by decide) (by decide)

def c43ccf95a4a6af434 : Rule (edge cfaee3d3f50457cf6) :=
  labelled_rule cfaee3d3f50457cf6 c506505ea77394bb5 ce0e39ea745f2583f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c2d6946cea387d6d3) (by decide) (by decide)

theorem c45017f9427f666cc : Universal (edge c79f1ce3d39a5e62d) 20 :=
  by_window ([c7ffeda18e1fe2cfd, ca27bab6cd4e127bf, c4114484c35873b4b] : List (Rule (edge c79f1ce3d39a5e62d))).get 20 0 10 (by decide) (by decide)

def ccf5d9d49ebe34753 : Rule (edge cb26a455bec6d2c9e) :=
  labelled_rule cb26a455bec6d2c9e c4781a4657d72e7b6 c5b720621445e9aff ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @cff689a5877d1abec) (by decide) (by decide)

theorem c2fecafd673990b5c : Universal (edge c8d33bc78bad603c4) 25 :=
  by_window ([c7a0a22d4ffd8ee21, cc48f1a54d4892fa5] : List (Rule (edge c8d33bc78bad603c4))).get 25 1 10 (by decide) (by decide)

theorem cbd9c66965830a3a8 : Universal (edge ca666ebf84db14ac6) 18 :=
  ScoreSeed.by_scores ([c19abe79a9e463992, cd69cfb9f64a89ff4, c3b52da141e117cd6, c83f3e297da0cec50] : List (Rule (edge ca666ebf84db14ac6))).get 18 7 9 (by decide) cc6faa4dc3fa79a48

theorem ca10385db2ab10324 : Universal (edge cbfc3f1bddae544a2) 20 :=
  by_window ([c8c1ac70d34342309, cdf69e1245afc873b, c4e47f6a923da7cf9] : List (Rule (edge cbfc3f1bddae544a2))).get 20 0 10 (by decide) (by decide)

def c28875807ba8193a4 : Rule (edge cc4ac32fe628d946c) :=
  labelled_rule cc4ac32fe628d946c c4781a4657d72e7b6 c55c2cdb3e16dc26c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c20be328c2d905278) (by decide) (by decide)

theorem s108r0t2 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c7a446b2808bee893 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ca014efdb842c8dec) (by decide)

def c35a707400aebd80c : Rule (edge c1215f12d7e6237c4) :=
  labelled_rule c1215f12d7e6237c4 ceccf31fc2e66f594 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @c1177272ed99e17de) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c69daa926d27d6667 : Universal (edge c4379218e37cd0065) 17 :=
  by_window ([ca50987a66bfcad68, c1e4df842acf861a6] : List (Rule (edge c4379218e37cd0065))).get 17 1 8 (by decide) (by decide)

theorem s109pruned (j e : ℕ) (small : 12+j<22) (enough : s109coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c9c26324fd1f6da96) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c087a02cf4afb4496 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6fed124284bd7e3a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce9fe6a5d8fd1279f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c925c4e65c40a6d22) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c99cac6e26767ac8f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c5547a18f487bd2bf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c94f58f0fd47d52f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c45b2b178db3d6eeb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0ee42373da90c211 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ce290363b8f3ea83c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9e62fac294d61ae4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cf6f39e5b9c5f96b4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0ba24fdb75d38efd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cca4c4d09b97122b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9ae020883373e0ac (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c6da8b982284fb714) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c45953c3e1b85ac78 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c8a5d1fe9ad5ae93b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8699e381aa10263f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c36985ced44d95588) (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

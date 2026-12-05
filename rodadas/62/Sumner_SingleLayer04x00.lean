import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem cac88af3a64bc5a95 : Universal (edge cb1cb73d5f9caf19a) 24 := by
  intro V _ R law room; exact single cd2164f901ac61071 R law (by change 24≤_; omega)

def ca5f3dde172f060c4 : Rule (edge ce097acd6d3a21f6e) :=
  labelled_rule ce097acd6d3a21f6e c542af5057f3c763f c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c4ae815913e644203) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8e6dccd93258fc6b : Universal (edge c3efbd864916ee21e) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3efbd864916ee21e))).get ([c70dabf4097cdfe4a] : List (PortOrder.Rule (edge c3efbd864916ee21e))).get 28 14 (by decide) (by decide) (by decide)

theorem c0caa5e6f20f74889 : Universal (edge c69dc09836ef9e152) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c69dc09836ef9e152))).get ([cf98edabd40b6cbee] : List (PortOrder.Rule (edge c69dc09836ef9e152))).get 30 15 (by decide) (by decide) (by decide)

theorem cf6b77e123f5ca4ff : Universal (edge c1f0dc34c0a234bda) 14 :=
  combine_pieces c1f0dc34c0a234bda ca64d3b95d4ccd371 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @c4d3c179989e96ead) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem c87d4e910a7e02b85 : Universal (edge cce21ac009cc76aae) 16 :=
  by_window ([c45720254613f126c] : List (Rule (edge cce21ac009cc76aae))).get 16 0 8 (by decide) (by decide)

theorem c734d0b6cc137ca9f : Universal (edge c7efec8037d4d31f8) 18 :=
  by_window ([c9df8906fc81dfbd7] : List (Rule (edge c7efec8037d4d31f8))).get 18 0 9 (by decide) (by decide)

theorem c5b6379aec0c8a0b3 : Universal (edge c56dc5df85b14aa31) 20 :=
  by_window ([cdacb126be2fb5102] : List (Rule (edge c56dc5df85b14aa31))).get 20 0 10 (by decide) (by decide)

theorem c95a6eb99c45f38ba : Universal (edge c9e17c93032be4104) 40 :=
  by_window ([c4294cd43674f00fb, c9a53cc33417f4460] : List (Rule (edge c9e17c93032be4104))).get 40 0 20 (by decide) (by decide)

def cbe05c903830ba1b1 : Rule (edge cd94c677547bf88b8) :=
  labelled_rule cd94c677547bf88b8 c3e2bf66ed6b41059 ced185cbadceea35b ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem c418be3d45fb6471c : Universal (edge c6e3aef26e7d01523) 29 :=
  ScoreSeed.by_scores ([ced4e611f8a500afd, cb2a32eed62354fea] : List (Rule (edge c6e3aef26e7d01523))).get 29 13 16 (by decide) (PortOrder.turn_middle (D:=edge c6e3aef26e7d01523) (E:=edge c78f0621f9a256364) (by decide) c14908997a819c1ed (by decide))

theorem c776315cc33786b65 : Universal (edge c1594396d645a5470) 17 :=
  combine_pieces c1594396d645a5470 c4d5763c17e694970 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 9 (by exact @c5d47bae03d533f18) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c0712467240e6c80d : Universal (edge c8b066a1412998bc1) 18 :=
  combine_pieces c8b066a1412998bc1 ca8b6a3cbbdf3cb93 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 9 (by exact @ceab3c2c9dd31e21a) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c6115dfb5209c7d67 : Universal (edge c08147e481ab02a77) 19 :=
  combine_pieces c08147e481ab02a77 c7efa76190f4c6625 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 9 (by exact @c107925af39f77ddb) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c6b011afad7c89148 : Universal (edge ceca19891099f8e61) 20 :=
  combine_pieces ceca19891099f8e61 ccd7727f233932711 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 9 (by exact @c40d5028de3192111) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c7e731ce331ed3f97 : Universal (edge cbb73801e23c6d113) 25 :=
  combine_pieces cbb73801e23c6d113 c64c3b569669177af c5f2da4e15b509d7d ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    16 16 (by exact @ce0210bc8b73c4767) (by exact @c826d99fbd1d1a0e7) (by decide) (by decide)

theorem cf6a93979d73da06b : Universal (edge c99b0d7f110269003) 20 :=
  by_window ([ca964517afd116976, c028bbc3e3abc42ae] : List (Rule (edge c99b0d7f110269003))).get 20 8 2 (by decide) (by decide)

theorem c980f4f10a108b4b6 : Universal (edge c317ad1db70535181) 18 :=
  by_window ([cf2ff28260de4526b, cc97f1f28857d9823] : List (Rule (edge c317ad1db70535181))).get 18 8 1 (by decide) (by decide)

theorem c19b8117560ea3f80 : Universal (edge c45ed36c5632d92ae) 18 :=
  LeafCertificates.relabel c45ed36c5632d92ae c3e2bf66ed6b41059 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @ce785ef0f05a6bdac) (by decide)

theorem ce620f9284d7db4f3 : Universal (edge c4c012bb9c90f9aa0) 17 :=
  combine_pieces c4c012bb9c90f9aa0 c6a2a73cc69847c07 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 9 (by exact @cd2ff7aa977527d65) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem ce131e8699d4a1738 : Universal (edge c2159230845705c80) 18 :=
  combine_pieces c2159230845705c80 cbdae09f5d23f3daf cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 9 (by exact @cff8143666cda583a) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem cc30850bad93caf3a : Universal (edge cd7b9afacf45b5e68) 19 :=
  combine_pieces cd7b9afacf45b5e68 cb437ef57cee460c9 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 9 (by exact @c609b95e552e7cf4d) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c845796b0753bf143 : Universal (edge cc25506da10d87829) 20 :=
  combine_pieces cc25506da10d87829 c82ad8bd9e11363d3 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 9 (by exact @cfe7e20a02d803e6b) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c0f292b18659013c8 : Universal (edge c7e872d89147511d7) 25 :=
  combine_pieces c7e872d89147511d7 c64c3b569669177af cfe84d1ea04da0720 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    16 16 (by exact @ce0210bc8b73c4767) (by exact @c137a8c0415131e25) (by decide) (by decide)

def cc22b48fa849405a0 : Rule (edge c9c4d29da06de647b) :=
  labelled_rule c9c4d29da06de647b c950e2680d78b690a cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 2 (by exact @c36c912e33654c194) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cbfe0982aaed9212f : Rule (edge c7e19e72c8d6b7248) :=
  labelled_rule c7e19e72c8d6b7248 c950e2680d78b690a c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 1 (by exact @c36c912e33654c194) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c23637b018737993a : Rule (edge c96fdc459974ec947) :=
  labelled_rule c96fdc459974ec947 c950e2680d78b690a ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem c8cd0542d290bf001 : Universal (edge c50c16b565e113b83) 18 :=
  combine_pieces c50c16b565e113b83 cfe0eaac91aeb3dd8 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 9 (by exact @c239fc06f7f34e465) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem cf73330c17013dcf5 : Universal (edge c5fb484f6c11eef7f) 19 :=
  combine_pieces c5fb484f6c11eef7f ceda454f7bf93fa49 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 9 (by exact @cf0886c772354fb69) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c1963413cd40f5b0f : Universal (edge c9fddb2ed5ae59bf6) 20 :=
  combine_pieces c9fddb2ed5ae59bf6 c0ae37ef04ff5dc83 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 9 (by exact @c1a8d08634e829ba7) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c2991557437f143a2 : Universal (edge cb4e304c4ac34ed8a) 26 :=
  combine_pieces cb4e304c4ac34ed8a c3ee4f0a90ec480f6 c64c3b569669177af ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 16 (by exact @c410feed88e155822) (by exact @ce0210bc8b73c4767) (by decide) (by decide)

theorem c3cb90763edc09d20 : Universal (edge cec7f4811759adfc6) 19 :=
  combine_pieces cec7f4811759adfc6 c458979d1229cca63 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 9 (by exact @cef712aba9b3e1779) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c8d4a77f509d7d0f6 : Universal (edge c0a9822e3b09216f6) 24 :=
  combine_pieces c0a9822e3b09216f6 c64c3b569669177af c215c22f04a64d017 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 15 (by exact @ce0210bc8b73c4767) (by exact @ca8b08a2e05be6a5a) (by decide) (by decide)

def c0dfbfcd8a16a8ab5 : Rule (edge ca525f22b3d81e717) :=
  labelled_rule ca525f22b3d81e717 ceba6991774b89ad7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @cea87eb3f2bc72606) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c18091dda469635e9 : Universal (edge c82c042589d150803) 24 :=
  by_window ([cc685ea37555a2886, cf569c6155e9c6943] : List (Rule (edge c82c042589d150803))).get 24 0 3 (by decide) (by decide)

theorem cab5d5cf72e2ebf6f : Universal (edge c20be74cd0b2a2066) 11 :=
  combine_pieces c20be74cd0b2a2066 c31c37b2f9ddbeef9 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @c7fc82f3ac596236e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c2630a73f29725213 : Rule (edge c349a66d0597c48d6) :=
  labelled_rule c349a66d0597c48d6 c450684e407155271 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9]).get
    11 6 (by exact @cf6541f4d1857485c) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c4231bf11688d8e54 : Universal (edge c0d044d4fd2b0edae) 17 :=
  combine_pieces c0d044d4fd2b0edae c6200cfaee516edbf ce90845e19bfecaba ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 9 (by exact @cbe6b6a5458f61eef) (by exact @cf4cdbd5453829a84) (by decide) (by decide)

theorem c9046e37ee29fce0a : Universal (edge c7fedc8527e844fc4) 15 :=
  combine_pieces c7fedc8527e844fc4 c44b60ebbb807fc8a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 2 (by exact @c8a0f81756cc5a5d6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c2e2bafb58e7e5a3c : Universal (edge c7823784e1169c963) 12 :=
  by_window ([c55abdcad11d20427, c9d0bbc00abf667de] : List (Rule (edge c7823784e1169c963))).get 12 0 6 (by decide) (by decide)

def c40291d2c95519002 : Rule (edge c3afe19e5c7b797f5) :=
  labelled_rule c3afe19e5c7b797f5 c973175dff893317f c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 6 (by exact @cdce7a2ff4ff3d89f) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c057beee9cdf44614 : Universal (edge cc1d9c0afc95281a8) 18 :=
  combine_pieces cc1d9c0afc95281a8 cec194e6d48db8629 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @c92458c72f04d6e4d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c728ce644fe53289b : Rule (edge cde454d70ebc04b58) :=
  labelled_rule cde454d70ebc04b58 c762cfb24d5c4a0f4 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7]).get
    12 0 (by exact @cefa583c52ac30147) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3bbb6dd0cf335b0a : Universal (edge c2f996e5041692638) 14 :=
  combine_pieces c2f996e5041692638 c63aa8836c8c14768 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @c338e18c2570b0335) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cfcc960da1598b981 : Universal (edge cb462b7bb59309abe) 11 :=
  combine_pieces cb462b7bb59309abe c5697bdab40b3a823 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @cf54af7bbdc42c1e8) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c63ec2c55fae4f57c : Rule (edge c9ac3ecaaf303a109) :=
  labelled_rule c9ac3ecaaf303a109 cf5182730637a8530 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @ca975629100fcaf30) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c7336a69d58639502 : Universal (edge cc83048980265dbeb) 21 :=
  by_window ([c731c98f979dd655c, c1d9a9542c056da82] : List (Rule (edge cc83048980265dbeb))).get 21 0 6 (by decide) (by decide)

def c5c31aa94f72582f3 : Rule (edge c4c724989e7cb8fe8) :=
  labelled_rule c4c724989e7cb8fe8 c259d838daf1c3e3b c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    18 6 (by exact @c25dec165aabd898a) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c039342c9ae36f605 : Universal (edge c636094ce3a9e4416) 14 :=
  combine_pieces c636094ce3a9e4416 c543d5f2c46656922 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @cdafbacf7034399ae) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cbfec1f7e27e018e4 : Universal (edge ccca13c0ab7e0ff95) 16 :=
  combine_pieces ccca13c0ab7e0ff95 cc30c5fc0fe49aeeb c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @cec99f5f729bbdda5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c83842163bb99d4fa : Universal (edge c3fb04d46f50b50d4) 17 :=
  combine_pieces c3fb04d46f50b50d4 c52009381924594f7 cc962598e67cba5dd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 7 (by exact @c69b284b4f4a2ff04) (by exact @ca9dfafb454a489f3) (by decide) (by decide)

theorem c3a51ff59630460ff : Universal (edge c894ea207cd9d4cf6) 15 :=
  LeafCertificates.relabel c894ea207cd9d4cf6 c973175dff893317f ([5, 2, 6, 7, 1, 3, 4, 0, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @cdce7a2ff4ff3d89f) (by decide)

theorem c8dc92c49049842aa : Universal (edge c275299acbc8615bb) 20 :=
  combine_pieces c275299acbc8615bb c531d34c058351c05 cf731efb19ad8ba0a ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 9 (by exact @c90437bb6ea41af9d) (by exact @c28996717f1746e3a) (by decide) (by decide)

theorem c48ba1fce273d2108 : Universal (edge c8b325fe6066ad096) 18 :=
  combine_pieces c8b325fe6066ad096 c21da3823cc625f22 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @cf2c890282efaa2ee) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c400897bb601ac318 : Universal (edge c5f167e4705e0b19b) 18 :=
  combine_pieces c5f167e4705e0b19b c531d34c058351c05 cc962598e67cba5dd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 7 (by exact @c90437bb6ea41af9d) (by exact @ca9dfafb454a489f3) (by decide) (by decide)

theorem c372bef41912f84d8 : Universal (edge cb2ba1b9d044c8610) 17 :=
  LeafCertificates.relabel cb2ba1b9d044c8610 cf5182730637a8530 ([5, 2, 6, 7, 1, 3, 4, 0, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @ca975629100fcaf30) (by decide)

def c01a000e291042c71 : Rule (edge ce1e7bd076606f2f2) :=
  labelled_rule ce1e7bd076606f2f2 ce637033a59886786 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @c2521e3377f8de539) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c27cf2fadd24e0a00 : Universal (edge c522ff4aa18278f66) 17 :=
  combine_pieces c522ff4aa18278f66 c2a0324987ab9f168 cc962598e67cba5dd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 7 (by exact @c4bec72991a7552fa) (by exact @ca9dfafb454a489f3) (by decide) (by decide)

theorem c9e096ccb74bb9c9f : Universal (edge c8696a518f4133b5c) 15 :=
  combine_pieces c8696a518f4133b5c c2a0324987ab9f168 ca724998f4ebc30ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 5 (by exact @c4bec72991a7552fa) (by exact @cb438ffa1de7ecb49) (by decide) (by decide)

theorem c14f85fd85f6c9e85 : Universal (edge cf49b37f660e579a3) 14 :=
  combine_pieces cf49b37f660e579a3 c44cac58cf62d20eb c51a0a3267058d98f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 7 (by exact @cb4b2be2d17b40b9b) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

def cf29bf081ef1d5005 : Rule (edge cbd3cc5fd6c3e5a35) :=
  labelled_rule cbd3cc5fd6c3e5a35 c506505ea77394bb5 c3dcce8a6c0da4642 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c6af719a74e50b423) (by decide) (by decide)

theorem c211b08fd99f6ba68 : Universal (edge ce4cfb93551655ac1) 18 :=
  combine_pieces ce4cfb93551655ac1 c0ea8e52a5bfa5a82 cc962598e67cba5dd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 7 (by exact @c62c84872cc50f8bd) (by exact @ca9dfafb454a489f3) (by decide) (by decide)

theorem c3474f7796f092e27 : Universal (edge c137733599a5b6124) 17 :=
  combine_pieces c137733599a5b6124 c0ea8e52a5bfa5a82 ca724998f4ebc30ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 5 (by exact @c62c84872cc50f8bd) (by exact @cb438ffa1de7ecb49) (by decide) (by decide)

theorem c6f6f807cf1154c26 : Universal (edge ccae657531de3dc28) 15 :=
  combine_pieces ccae657531de3dc28 cca6a4475c7470d6a ca724998f4ebc30ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 5 (by exact @cbbbfa37dfabb946b) (by exact @cb438ffa1de7ecb49) (by decide) (by decide)

theorem cc5a106a766f9c41a : Universal (edge cdab1508a9ae21860) 15 :=
  combine_pieces cdab1508a9ae21860 c3dcce8a6c0da4642 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @c6af719a74e50b423) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c53a85d9362c2196a : Universal (edge cf8371569c45229c8) 15 :=
  combine_pieces cf8371569c45229c8 cca6a4475c7470d6a c6908af8c87dfe9b6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @cbbbfa37dfabb946b) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem c2fe7a649688823d6 : Universal (edge cb30a555c220f1a6a) 12 :=
  LeafCertificates.relabel cb30a555c220f1a6a ceba6991774b89ad7 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @cea87eb3f2bc72606) (by decide)

theorem cad4ad9db15f261b9 : Universal (edge c9a80b73c093d971d) 16 :=
  combine_pieces c9a80b73c093d971d c44cac58cf62d20eb cb369f3a5b060e1a2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 9 (by exact @cb4b2be2d17b40b9b) (by exact @c4728d7666d542efb) (by decide) (by decide)

theorem c879a72a007ccf1db : Universal (edge ce8d6ecdbb0f84d3f) 13 :=
  combine_pieces ce8d6ecdbb0f84d3f c44cac58cf62d20eb c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @cb4b2be2d17b40b9b) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c7cc2d9b8322f93e2 : Universal (edge cc2200d9ae196df88) 24 := by
  intro V _ R law room; exact single c101b6a5ae5e18ca2 R law (by change 23≤_; omega)

theorem c5fd45b904b3c2c53 : Universal (edge c85529dd509aca530) 10 :=
  combine_pieces c85529dd509aca530 c08d53ae582677b5c c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @ca3d4ea2d8f6e19b1) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cfb19a972485820f4 : Rule (edge cf928ea669e1068fe) :=
  labelled_rule cf928ea669e1068fe c506505ea77394bb5 c3ddeadd64e057bac ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c5ef552ec9c53a07f) (by decide) (by decide)

theorem c035e7b95d1186b82 : Universal (edge ce129fb70b128ad66) 16 :=
  by_window ([ccd4934797d732cc7, c4fa835a9bf609e50] : List (Rule (edge ce129fb70b128ad66))).get 16 6 2 (by decide) (by decide)

theorem c62c7930e30daab3f : Universal (edge c9f5fa34bf5839164) 14 :=
  combine_pieces c9f5fa34bf5839164 c543d5f2c46656922 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @cdafbacf7034399ae) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c60d4d731a06f6c84 : Rule (edge cce68eaa859e5a545) :=
  labelled_rule cce68eaa859e5a545 c333a878e83ea8d96 c1a047f5132597b66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 11 (by exact @c23283b870e88006f) (by exact @cb280ae1ad77904a5) (by decide) (by decide)

def c230bb43e5b595353 : Rule (edge ced97795a3f6dc122) :=
  labelled_rule ced97795a3f6dc122 c333a878e83ea8d96 c9f7e7f9e735e3969 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c8e1b072379b01a93) (by decide) (by decide)

def cca3f7e9c9464151e : Rule (edge ca39c7470f3ce2bcb) :=
  labelled_rule ca39c7470f3ce2bcb c39922b1b82fd3bdd ca0179bf547283cf9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @cda602b2e191c54af) (by decide) (by decide)

theorem c2acb676d4a8d0b3c : Universal (edge cb2c7a26d27a44692) 16 :=
  combine_pieces cb2c7a26d27a44692 cc30c5fc0fe49aeeb c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @cec99f5f729bbdda5) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c957078d2c7798ca5 : Universal (edge c60adc17db0d71491) 17 :=
  combine_pieces c60adc17db0d71491 c52009381924594f7 cff40d2ed260918f0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 7 (by exact @c69b284b4f4a2ff04) (by exact @cab3845b0147c9242) (by decide) (by decide)

def c55028439814ab246 : Rule (edge c5d714b0abc185f45) :=
  labelled_rule c5d714b0abc185f45 c333a878e83ea8d96 ce7b2573be2e0d59a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @c1eb18eee52afc0f5) (by decide) (by decide)

def ca394c0b41a846afe : Rule (edge c26e0f4fdc17675c5) :=
  labelled_rule c26e0f4fdc17675c5 c333a878e83ea8d96 c3c1a911e867db59a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @ce20f21baa9e982dd) (by decide) (by decide)

theorem cfcba538278eff26c : Universal (edge ca1c1631f3beaebf6) 20 :=
  combine_pieces ca1c1631f3beaebf6 c531d34c058351c05 c7af2a3024c59d00c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 9 (by exact @c90437bb6ea41af9d) (by exact @c24dec78292ceb431) (by decide) (by decide)

theorem c21dc64543130728f : Universal (edge c361dcbc5bd92fc78) 18 :=
  combine_pieces c361dcbc5bd92fc78 c21da3823cc625f22 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @cf2c890282efaa2ee) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cba956faeeda3fe3b : Universal (edge c4fec9b8800f4482a) 18 :=
  combine_pieces c4fec9b8800f4482a c531d34c058351c05 cff40d2ed260918f0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 7 (by exact @c90437bb6ea41af9d) (by exact @cab3845b0147c9242) (by decide) (by decide)

def cec2f6b285e61c840 : Rule (edge c812c23afef90f804) :=
  labelled_rule c812c23afef90f804 c39922b1b82fd3bdd caf03e93f63e45beb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @ca788e3614ccd171a) (by decide) (by decide)

def cb5ea9fff641b6223 : Rule (edge ca066344dd7afdbb9) :=
  labelled_rule ca066344dd7afdbb9 cfa5a6737a71bb9de c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @c5a95a95e85911acc) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c6c675ad4ba258ca5 : Rule (edge c7b47a90e20921d81) :=
  labelled_rule c7b47a90e20921d81 c506505ea77394bb5 cfa5a6737a71bb9de ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c5a95a95e85911acc) (by decide) (by decide)

theorem ce424a00eac80a0d8 : Universal (edge c9a1707bb7ba8da92) 13 :=
  combine_pieces c9a1707bb7ba8da92 c13f07c0420da3107 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @c7c380551aa36418d) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ce90c5e9f4faf0572 : Universal (edge cfa0724d06817c548) 18 :=
  combine_pieces cfa0724d06817c548 c63a9fdf2d8424a7a c7af2a3024c59d00c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 9 (by exact @c6d8e5b1755ba2c06) (by exact @c24dec78292ceb431) (by decide) (by decide)

theorem ceae9ba750c21a160 : Universal (edge c1d1effd1b432fa4b) 12 :=
  combine_pieces c1d1effd1b432fa4b c6490564fe40332d6 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    12 1 (by exact @c588a5a9ab41ec76a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c868fe6fff0940fd1 : Universal (edge c37cde93e95156b8b) 17 :=
  combine_pieces c37cde93e95156b8b c5b68179a8ce75502 c7af2a3024c59d00c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 9 (by exact @ca3d398487315fa51) (by exact @c24dec78292ceb431) (by decide) (by decide)

theorem c75cabb77331814a5 : Universal (edge c4ad3ceaeecda0f46) 14 :=
  combine_pieces c4ad3ceaeecda0f46 c86336c2743ed9143 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    14 1 (by exact @c7332a0fc0745ba93) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cb087b620fdffbbca : Universal (edge cd4dae1ecd8907fe3) 12 :=
  combine_pieces cd4dae1ecd8907fe3 cdcf55e477d10267b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @cd25ca1333ffdbc86) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ccc9200e37c6812a8 : Universal (edge c3143ddff4c3e2a86) 13 :=
  combine_pieces c3143ddff4c3e2a86 c82cacb787819a799 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    13 1 (by exact @c7895fb0bc624bf6e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c13737f1286001973 : Rule (edge c423a3229a65ed782) :=
  labelled_rule c423a3229a65ed782 c506505ea77394bb5 c9a72eb0151e2b7e9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c153902b736bfd066) (by decide) (by decide)

theorem c9feb9e21ab210439 : Universal (edge c9a985f0b338ffb2f) 18 :=
  combine_pieces c9a985f0b338ffb2f c0ea8e52a5bfa5a82 cff40d2ed260918f0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 7 (by exact @c62c84872cc50f8bd) (by exact @cab3845b0147c9242) (by decide) (by decide)

def c9a4d5c5565961ae5 : Rule (edge c23fa343234a586ef) :=
  labelled_rule c23fa343234a586ef c39922b1b82fd3bdd c66da4302f4ca6f89 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @cc7e98e5abc9868ca) (by decide) (by decide)

theorem c37410c6ae1536bbb : Universal (edge c866c80b9f662b91d) 17 :=
  combine_pieces c866c80b9f662b91d c0ea8e52a5bfa5a82 cb08df841ae3edc70 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 5 (by exact @c62c84872cc50f8bd) (by exact @c42fa995d883ceecf) (by decide) (by decide)

theorem c61d7d59938191a39 : Universal (edge c58dae30984531999) 11 :=
  combine_pieces c58dae30984531999 cfa5a6737a71bb9de c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    11 1 (by exact @c5a95a95e85911acc) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c69cb0989800dc62b : Universal (edge c38483c55391eeabe) 17 :=
  by_window ([cd14e05305cdde5c0, cea57aba8e57768f9] : List (Rule (edge c38483c55391eeabe))).get 17 0 8 (by decide) (by decide)

theorem c0f78af2346bf49ec : Universal (edge c3b5b048301c48265) 10 :=
  combine_pieces c3b5b048301c48265 c08d53ae582677b5c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @ca3d4ea2d8f6e19b1) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cade53b184c0e76b4 : Universal (edge c387dbd8ff20cc771) 16 :=
  combine_pieces c387dbd8ff20cc771 c4b82669a23e3959d c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @ccbb2f9e87b254db7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cea513c24ec979be1 : Rule (edge cb6675d776e2fcb75) :=
  labelled_rule cb6675d776e2fcb75 c7f26bb9220e70106 ca0179bf547283cf9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @cda602b2e191c54af) (by decide) (by decide)

def cf63186a6a7ff33bf : Rule (edge c4f0a0029d13d2941) :=
  labelled_rule c4f0a0029d13d2941 c4038fb9b25c265fd c1a047f5132597b66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @cb280ae1ad77904a5) (by decide) (by decide)

def cc6af05176412b81a : Rule (edge c62d073e62b193a3f) :=
  labelled_rule c62d073e62b193a3f c4038fb9b25c265fd c2de8799870cf0c0a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @c86b137d94a6f855c) (by decide) (by decide)

theorem cad0164360c951862 : Universal (edge c5b79eab7a3856bc0) 12 :=
  combine_pieces c5b79eab7a3856bc0 c6490564fe40332d6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @c588a5a9ab41ec76a) (by exact @c23283b870e88006f) (by decide) (by decide)

def c339d7dffb89ba8ad : Rule (edge c19ab7cca51f5f967) :=
  labelled_rule c19ab7cca51f5f967 c506505ea77394bb5 ca8c551f3062e9dd4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c4a9abb9c7614ad76) (by decide) (by decide)

def c687f87420fcdcea5 : Rule (edge c5abc208eadbe19e0) :=
  labelled_rule c5abc208eadbe19e0 ca62d18ca48b3dfa8 c084232bdb4eeb225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @c0438b30a0b68fe7b) (by exact @c97ca75bbbb599771) (by decide) (by decide)

def c1481b85e0f33d4bd : Rule (edge cd6fb8952e465ed71) :=
  labelled_rule cd6fb8952e465ed71 ca62d18ca48b3dfa8 c06aabd9c3b7eeb56 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @c0438b30a0b68fe7b) (by exact @c25368d1ff3cf3661) (by decide) (by decide)

theorem c6320a3260da354b7 : Universal (edge c7a7bf7b7374a490c) 14 :=
  LeafCertificates.relabel c7a7bf7b7374a490c c63aa8836c8c14768 ([1, 2, 0, 6, 7, 8, 3, 4, 5]).get true (by decide) (by decide) (by exact @c338e18c2570b0335) (by decide)

theorem c9cb298485048d3cb : Universal (edge c4ad08aa3b57b5015) 11 :=
  LeafCertificates.relabel c4ad08aa3b57b5015 c5697bdab40b3a823 ([1, 2, 0, 6, 7, 3, 4, 5]).get true (by decide) (by decide) (by exact @cf54af7bbdc42c1e8) (by decide)

def c0d6dc0aaff419d59 : Rule (edge cf5ef1201280c0277) :=
  labelled_rule cf5ef1201280c0277 c506505ea77394bb5 c084232bdb4eeb225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c97ca75bbbb599771) (by decide) (by decide)

theorem ca7242307319b204a : Universal (edge c215d7fa1d6fa75f5) 15 :=
  LeafCertificates.relabel c215d7fa1d6fa75f5 c44b60ebbb807fc8a ([1, 2, 0, 7, 8, 9, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @c8a0f81756cc5a5d6) (by decide)

theorem c15c0b74a9f7196a2 : Universal (edge c79c468a6557d2cd2) 16 :=
  by_window ([c8aff906260a0a016, ca7bcdc1f3dc1cddf] : List (Rule (edge c79c468a6557d2cd2))).get 16 8 0 (by decide) (by decide)

def c8ea43df130be3d18 : Rule (edge cf062b4782c26e389) :=
  labelled_rule cf062b4782c26e389 c7f26bb9220e70106 c084232bdb4eeb225 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c97ca75bbbb599771) (by decide) (by decide)

def c4939f6dc82402976 : Rule (edge c62f73e3b780ee5c4) :=
  labelled_rule c62f73e3b780ee5c4 c7f26bb9220e70106 c06aabd9c3b7eeb56 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @ccc703347109a2ab0) (by exact @c25368d1ff3cf3661) (by decide) (by decide)

def c7718e3deccfb5bfa : Rule (edge c81bc31c65a8e673a) :=
  labelled_rule c81bc31c65a8e673a c4038fb9b25c265fd c5064304ac13eecb4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @c6f70c96d51671c06) (by decide) (by decide)

theorem c15eb61f0f0db6bb6 : Universal (edge c6cefcca97abb9c27) 20 :=
  by_window ([c3dbf5adb6cae3b0f, c5f298e7e5c378188] : List (Rule (edge c6cefcca97abb9c27))).get 20 10 0 (by decide) (by decide)

def c371d17231054d4ca : Rule (edge c2e18986bb6a172cc) :=
  labelled_rule c2e18986bb6a172cc ca1e37c24fc6af8bb c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    16 0 (by exact @c1bd4be456e269d48) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9e7828198f60bdaa : Rule (edge c6a19cc5c958ef656) :=
  labelled_rule c6a19cc5c958ef656 c23c160a343dda29e c543d5f2c46656922 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @cdafbacf7034399ae) (by decide) (by decide)

def c506aecafb390663c : Rule (edge cc9d0cb8a54c65b00) :=
  labelled_rule cc9d0cb8a54c65b00 c23c160a343dda29e c69f3bb2432dd9561 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @cc30eaabc1b575864) (by decide) (by decide)

theorem c08830770f24c670b : Universal (edge c2d6c4da6ac8dcdec) 18 :=
  by_window ([cc148835e9a9eb328, c100cb8a70b8c4015] : List (Rule (edge c2d6c4da6ac8dcdec))).get 18 0 8 (by decide) (by decide)

theorem cb7ecbcef46db8235 : Universal (edge cb17bdafdc81799c7) 19 :=
  by_window ([cc4e65ea2e5db92de, c2edb1299f3c08ada] : List (Rule (edge cb17bdafdc81799c7))).get 19 1 9 (by decide) (by decide)

def ccc4c78ea3ee2810f : Rule (edge ced01f9c9b5c59624) :=
  labelled_rule ced01f9c9b5c59624 c506505ea77394bb5 c69f3bb2432dd9561 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc30eaabc1b575864) (by decide) (by decide)

def c5d5f694851387dbf : Rule (edge c2c9e3bc804538b83) :=
  labelled_rule c2c9e3bc804538b83 c333a878e83ea8d96 ccb0101e77b39b984 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @cb28be950fbcf4c84) (by decide) (by decide)

def cdec298d45c742ae3 : Rule (edge c4825fe9cec0b7bd5) :=
  labelled_rule c4825fe9cec0b7bd5 c5a892628da37567a c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3)]).get
    10 4 (by exact @c66b682fdcb75905e) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ca555dbb14d1ca1c6 : Rule (edge c4825fe9cec0b7bd5) :=
  labelled_rule c4825fe9cec0b7bd5 c333a878e83ea8d96 c055385ce57fec9bc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cff4f2942cce02dd5) (by decide) (by decide)

def c5829584a0d3635d5 : Rule (edge c2c9e3bc804538b83) :=
  labelled_rule c2c9e3bc804538b83 c318e866e782d32cc cc30c5fc0fe49aeeb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cec99f5f729bbdda5) (by decide) (by decide)

def c5bc8d12bb9f59c3f : Rule (edge c67dc02148c4f7f35) :=
  labelled_rule c67dc02148c4f7f35 c333a878e83ea8d96 cc30c5fc0fe49aeeb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @cec99f5f729bbdda5) (by decide) (by decide)

def cb24f02a340d6de92 : Rule (edge c3dc710a3820bbfdb) :=
  labelled_rule c3dc710a3820bbfdb c4038fb9b25c265fd cc30c5fc0fe49aeeb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @cec99f5f729bbdda5) (by decide) (by decide)

theorem cb4f73e39095d11ba : Universal (edge cae7bc9e2425e91d0) 20 :=
  by_window ([cb820a13a5e7452e3, c66caf298831a399d] : List (Rule (edge cae7bc9e2425e91d0))).get 20 0 10 (by decide) (by decide)

theorem cc99f6c9fbc9dc423 : Universal (edge cd7b71325263cef68) 21 :=
  combine_pieces cd7b71325263cef68 c531d34c058351c05 c7517c4eb6b9365ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 10 (by exact @c90437bb6ea41af9d) (by exact @c33502228f278a7e3) (by decide) (by decide)

def ca91e9f04afdb2c46 : Rule (edge caa810bd72bf2f8d9) :=
  labelled_rule caa810bd72bf2f8d9 c333a878e83ea8d96 c4aea97b39a260247 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c9fef090da307012d) (by decide) (by decide)

def c7fdd03c560c92be3 : Rule (edge ced9cd27067ee846a) :=
  labelled_rule ced9cd27067ee846a c5a892628da37567a c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @c66b682fdcb75905e) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cdd467dc23b889e8c : Rule (edge ced9cd27067ee846a) :=
  labelled_rule ced9cd27067ee846a c333a878e83ea8d96 c0147f3f776f068bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c454cf944a776781b) (by decide) (by decide)

def cbbe349ef51240058 : Rule (edge caa810bd72bf2f8d9) :=
  labelled_rule caa810bd72bf2f8d9 c318e866e782d32cc c21da3823cc625f22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @cf2c890282efaa2ee) (by decide) (by decide)

def cec1c8157beb53fbd : Rule (edge c6f15ec0aeb47dee0) :=
  labelled_rule c6f15ec0aeb47dee0 c333a878e83ea8d96 c21da3823cc625f22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @cf2c890282efaa2ee) (by decide) (by decide)

def c6191cfffa3b9d370 : Rule (edge cd0ff8b9cfd17bfc9) :=
  labelled_rule cd0ff8b9cfd17bfc9 c4038fb9b25c265fd c21da3823cc625f22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @cf2c890282efaa2ee) (by decide) (by decide)

theorem cbf31ac7fb92ae368 : Universal (edge c7b69021431a5bb19) 24 :=
  by_window ([c40bf4715459a16d8, cb789a103b13bd079] : List (Rule (edge c7b69021431a5bb19))).get 24 0 12 (by decide) (by decide)

theorem c4de88a15cea1b3cf : Universal (edge c811a1b957db76496) 17 :=
  combine_pieces c811a1b957db76496 c63a9fdf2d8424a7a c7f26bb9220e70106 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 8 (by exact @c6d8e5b1755ba2c06) (by exact @ccc703347109a2ab0) (by decide) (by decide)

def cec7659bd2295473d : Rule (edge c0185da79f2aaf14b) :=
  labelled_rule c0185da79f2aaf14b c506505ea77394bb5 c4aaedb00071d6d67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @cd5c538e2ec6f897e) (by decide) (by decide)

theorem c847ba40d4853f49b : Universal (edge c33d7e994ca1fd3d8) 15 :=
  combine_pieces c33d7e994ca1fd3d8 c63a9fdf2d8424a7a c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @c6d8e5b1755ba2c06) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c372bb3f2c403cc77 : Universal (edge c8d34914092748df0) 8 :=
  combine_pieces c8d34914092748df0 c4aaedb00071d6d67 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @cd5c538e2ec6f897e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cd1cd0fdaa8ad6d51 : Rule (edge cfb822fd9407456a5) :=
  labelled_rule cfb822fd9407456a5 c9e92f104b09999a6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6]).get
    8 3 (by exact @c9f1c7b23e3c54f8b) (by exact @c23283b870e88006f) (by decide) (by decide)

def c8364b2649efd4c91 : Rule (edge cfb822fd9407456a5) :=
  labelled_rule cfb822fd9407456a5 cfd6e3ff75ea623d1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c44e3d8374748f241) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c87bf92e79626b888 : Rule (edge c607a884cafc2fb48) :=
  labelled_rule c607a884cafc2fb48 c2267d47eaa49385a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7]).get
    10 3 (by exact @c3e34788b5379dc6b) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c12b43057124f3d96 : Universal (edge c031fa773b544c249) 20 :=
  by_window ([cad1893a24c5cf8ff, ce21d48472fd02acf] : List (Rule (edge c031fa773b544c249))).get 20 0 10 (by decide) (by decide)

def c22ed04f8a21fc783 : Rule (edge cd2b71e5ea85acf40) :=
  labelled_rule cd2b71e5ea85acf40 c23c160a343dda29e c13f07c0420da3107 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @c3eac7d81e22cfc6b) (by exact @c7c380551aa36418d) (by decide) (by decide)

theorem c6eae869325afc894 : Universal (edge ca3c8a7caadfa0aaa) 20 :=
  combine_pieces ca3c8a7caadfa0aaa cca6a4475c7470d6a c7517c4eb6b9365ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 10 (by exact @cbbbfa37dfabb946b) (by exact @c33502228f278a7e3) (by decide) (by decide)

theorem c2e1fc59b9cb96711 : Universal (edge cbff43dd24e9c24cc) 16 :=
  LeafCertificates.relabel cbff43dd24e9c24cc ca1e37c24fc6af8bb ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c1bd4be456e269d48) (by decide)

theorem cbfd90ae40b9fcad1 : Universal (edge ce1fbfb5cd67674ef) 18 :=
  combine_pieces ce1fbfb5cd67674ef cca6a4475c7470d6a c7f26bb9220e70106 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 8 (by exact @cbbbfa37dfabb946b) (by exact @ccc703347109a2ab0) (by decide) (by decide)

theorem c5dd663f53f4319b9 : Universal (edge cee72dbe2436093ec) 16 :=
  combine_pieces cee72dbe2436093ec cca6a4475c7470d6a c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @cbbbfa37dfabb946b) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cf2d30719a3694c3e : Rule (edge ce1b93ec524cd37e3) :=
  labelled_rule ce1b93ec524cd37e3 c2267d47eaa49385a c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inr (.inl 3)]).get
    10 4 (by exact @c3e34788b5379dc6b) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c2b0cb91f0d394677 : Rule (edge cbfe325657016cc90) :=
  labelled_rule cbfe325657016cc90 cc273e4252605dfde c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inr (.inl 3)]).get
    12 4 (by exact @c89626ed476ad41e4) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c7d383a7b315eb8ee : Rule (edge cbfe325657016cc90) :=
  labelled_rule cbfe325657016cc90 cdee13f02b5aaa1be c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @ca6a325bdb7d22871) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb2b24ba3dd9ba800 : Rule (edge cddfaa4c025573be2) :=
  labelled_rule cddfaa4c025573be2 c23c160a343dda29e c3dcce8a6c0da4642 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 15 (by exact @c3eac7d81e22cfc6b) (by exact @c6af719a74e50b423) (by decide) (by decide)

theorem cabf53a0a6b0ecf6d : Universal (edge cb5e1a7131de6701f) 20 :=
  by_window ([c70876495b42c3886, c30c955812092c1cd] : List (Rule (edge cb5e1a7131de6701f))).get 20 0 10 (by decide) (by decide)

def ce6f1bf4f6874ec9c : Rule (edge c927cb0b667b04fdf) :=
  labelled_rule c927cb0b667b04fdf c506505ea77394bb5 c978c80bfdc313875 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 6 (by exact @c7227043c9b76d235) (by exact @c31d0b8999bbc319e) (by decide) (by decide)

theorem c1d059fb97f229c07 : Universal (edge c4f8badc6a305dde0) 11 :=
  LeafCertificates.relabel c4f8badc6a305dde0 c31c37b2f9ddbeef9 ([1, 2, 0, 7, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @c7fc82f3ac596236e) (by decide)

theorem cc4087c1397f6af74 : Universal (edge c39afaebc3999e4c2) 14 :=
  by_window ([c1e21b60ac75be4fa, c3eb08d2a8e38db56] : List (Rule (edge c39afaebc3999e4c2))).get 14 5 0 (by decide) (by decide)

def c4f02ac652d05ae09 : Rule (edge ca72d3b6827406906) :=
  labelled_rule ca72d3b6827406906 c23c160a343dda29e c978c80bfdc313875 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 6 (by exact @c3eac7d81e22cfc6b) (by exact @c31d0b8999bbc319e) (by decide) (by decide)

theorem c6ffcc013a96b54f5 : Universal (edge c460e0f63b9e6fda4) 16 :=
  by_window ([c2362582372fa0668, c1027694694e9be58] : List (Rule (edge c460e0f63b9e6fda4))).get 16 0 8 (by decide) (by decide)

theorem c90be951fb4411891 : Universal (edge cae874f234992df7c) 20 :=
  by_window ([cd06b055b88ec7224, c4046d222ca9b02c5, ccdd8561a9d53a57a] : List (Rule (edge cae874f234992df7c))).get 20 6 0 (by decide) (by decide)

theorem c2a80cc858f0d06cc : Universal (edge cc75d4a35d0cdd7f6) 15 :=
  LeafCertificates.relabel cc75d4a35d0cdd7f6 c950e2680d78b690a ([4, 0, 1, 2, 3, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c36c912e33654c194) (by decide)

theorem c3600e7ac25dda520 : Universal (edge cd5116df07d1405f3) 24 := by
  intro V _ R law room; exact single c629e1053902fd8af R law (by change 24≤_; omega)

theorem c4d69a8308d941855 : Universal (edge c18c3f6503bb226fc) 26 := by
  intro V _ R law room; exact single ce7239fa65acf9851 R law (by change 26≤_; omega)

theorem cfe4da57830b20b58 : Universal (edge cf6541d7024222bf3) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf6541d7024222bf3))).get ([c9171de56dcf1cab3] : List (PortOrder.Rule (edge cf6541d7024222bf3))).get 28 14 (by decide) (by decide) (by decide)

theorem c00a4c86d50826e71 : Universal (edge c4a51f3cc7a729175) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4a51f3cc7a729175))).get ([c85653545d5a04f9e] : List (PortOrder.Rule (edge c4a51f3cc7a729175))).get 30 15 (by decide) (by decide) (by decide)

theorem c93448a98cd880f05 : Universal (edge c884a99ac43df9c33) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c884a99ac43df9c33))).get ([c6ddcf0432ac908d8] : List (PortOrder.Rule (edge c884a99ac43df9c33))).get 32 16 (by decide) (by decide) (by decide)

theorem c8b06bec9afa95793 : Universal (edge c8f1fbca319019d84) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8f1fbca319019d84))).get ([cb3764678a16e33c8] : List (PortOrder.Rule (edge c8f1fbca319019d84))).get 34 17 (by decide) (by decide) (by decide)

theorem c4c1446b131cca3c9 : Universal (edge cd78bc39e663d2a45) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd78bc39e663d2a45))).get ([c70cb0de59875e238] : List (PortOrder.Rule (edge cd78bc39e663d2a45))).get 36 18 (by decide) (by decide) (by decide)

theorem c79a698e728368ad9 : Universal (edge c74dd0948570bbbd9) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c74dd0948570bbbd9))).get ([c4f36d53b52424ee2] : List (PortOrder.Rule (edge c74dd0948570bbbd9))).get 38 19 (by decide) (by decide) (by decide)

theorem c0a6d2e1646244de4 : Universal (edge c5c15c5f368f55f6d) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5c15c5f368f55f6d))).get ([c516f44b5e227ccc9] : List (PortOrder.Rule (edge c5c15c5f368f55f6d))).get 40 20 (by decide) (by decide) (by decide)

theorem cf1ded56f17318eca : Universal (edge c58bbadf0c767971b) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c58bbadf0c767971b))).get ([c3e79cad1cd93c5cf] : List (PortOrder.Rule (edge c58bbadf0c767971b))).get 42 21 (by decide) (by decide) (by decide)

theorem c15d0dfc66db13ddd : Universal (edge ccf3d6688d8d1faec) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccf3d6688d8d1faec))).get ([c568f3eeaaee4e618, cee3e8bde29976718] : List (PortOrder.Rule (edge ccf3d6688d8d1faec))).get 29 14 (by decide) (by decide) (by decide)

theorem ca9ce889e5e4ae515 : Universal (edge ca39bc7584e9e30d7) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca39bc7584e9e30d7))).get ([c81afb323960f8130, c86ea94a35198b777] : List (PortOrder.Rule (edge ca39bc7584e9e30d7))).get 31 15 (by decide) (by decide) (by decide)

theorem cd9d0e4dd4e4c2917 : Universal (edge c9ff3e00c59d3442b) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9ff3e00c59d3442b))).get ([cf0b1948a2f323cbf, ca76557a70445954a] : List (PortOrder.Rule (edge c9ff3e00c59d3442b))).get 33 16 (by decide) (by decide) (by decide)

theorem c8a437328fa5e72bb : Universal (edge c6c7f733bcac66213) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6c7f733bcac66213))).get ([cb8f9c35e06c0595c, c33d4a33eee4dca30] : List (PortOrder.Rule (edge c6c7f733bcac66213))).get 35 17 (by decide) (by decide) (by decide)

theorem c233060bbee0fb3c2 : Universal (edge c59f25d7394fee9d4) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c59f25d7394fee9d4))).get ([c2f8ceac234a8d908, c2f98f4c5ee137db2] : List (PortOrder.Rule (edge c59f25d7394fee9d4))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c6d5afdb11dfd9479 : PortOrder.Rule (edge c57c489cb79b292f2) :=
  PortOrder.labelled c57c489cb79b292f2 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c179ec7498f40ba15 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c179ec7498f40ba15 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2a0b4ad7b78135ad) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c57c489cb79b292f2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c179ec7498f40ba15 c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c5e7e7ee7b4af4374 : Universal (edge c525d1d461694922b) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c525d1d461694922b))).get ([cbf27c104ec9dde58, c2e7a18fae523c387] : List (PortOrder.Rule (edge c525d1d461694922b))).get 31 15 (by decide) (by decide) (by decide)

theorem c5f7a683bd8a42eea : Universal (edge ce3b990b2ac957295) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce3b990b2ac957295))).get ([c16949f5f79fe0873, ccd334dedff04b39b] : List (PortOrder.Rule (edge ce3b990b2ac957295))).get 33 16 (by decide) (by decide) (by decide)

theorem cab93a6a27fb1e520 : Universal (edge cf6c7369cfc391561) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf6c7369cfc391561))).get ([c10fc5edf42775962, c399fda5fcde80fe8] : List (PortOrder.Rule (edge cf6c7369cfc391561))).get 35 17 (by decide) (by decide) (by decide)

theorem c58ef72708a39085c : Universal (edge c723139187d514644) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c723139187d514644))).get ([cf855be2918a437f4, c7ac4c1a13c3db636] : List (PortOrder.Rule (edge c723139187d514644))).get 37 18 (by decide) (by decide) (by decide)

theorem c7eca8a73d3276610 : Universal (edge c05bd72c1bf1d04c5) 17 :=
  combine_pieces c05bd72c1bf1d04c5 c950e2680d78b690a c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c36c912e33654c194) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c6402fdef478cfc0e : Universal (edge c800929de5591588b) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c800929de5591588b))).get ([cf7f6e1f9bc7b83db, c1560369700467655] : List (PortOrder.Rule (edge c800929de5591588b))).get 33 16 (by decide) (by decide) (by decide)

theorem c4ed13c179dba0bd7 : Universal (edge c56ebf14cf02eae5e) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c56ebf14cf02eae5e))).get ([c052d1896d9180601, c65c5a97593e59cb3] : List (PortOrder.Rule (edge c56ebf14cf02eae5e))).get 35 17 (by decide) (by decide) (by decide)

theorem c4e54838dc02eb81d : Universal (edge c8b3d05f9bc04a5ea) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8b3d05f9bc04a5ea))).get ([c5a9a8fdda37913c2, cad3c9b3097f98adb] : List (PortOrder.Rule (edge c8b3d05f9bc04a5ea))).get 37 18 (by decide) (by decide) (by decide)

theorem cd8f00c937814a628 : Universal (edge c7f526578630fdee9) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7f526578630fdee9))).get ([c431493dec9313d58, cefab0ca9779d445d] : List (PortOrder.Rule (edge c7f526578630fdee9))).get 35 17 (by decide) (by decide) (by decide)

theorem cb80ac28f9a16893f : Universal (edge cb3ec3341bd4e9bcc) 10 :=
  LeafCertificates.relabel cb3ec3341bd4e9bcc c9f7e7f9e735e3969 ([1, 0, 4, 5, 6, 7, 2, 3]).get true (by decide) (by decide) (by exact @c8e1b072379b01a93) (by decide)

theorem ce0e556056d975e60 : Universal (edge c8c8f88694943db2d) 24 := by
  intro V _ R law room; exact single c462e98bd8a448914 R law (by change 24≤_; omega)

theorem cb63e71f498ae2c7e : Universal (edge cdd77cdd4abde72c8) 26 := by
  intro V _ R law room; exact single cc8c33793b5d3e23c R law (by change 26≤_; omega)

theorem cdac4e06f286d4624 : Universal (edge cd1d313a9f48c43b9) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd1d313a9f48c43b9))).get ([c53fb21f54be5d977] : List (PortOrder.Rule (edge cd1d313a9f48c43b9))).get 28 14 (by decide) (by decide) (by decide)

theorem c4bff64de919e4409 : Universal (edge c3b24c08fbdf3b9c5) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3b24c08fbdf3b9c5))).get ([ce1c4c3fd952ae71c] : List (PortOrder.Rule (edge c3b24c08fbdf3b9c5))).get 32 16 (by decide) (by decide) (by decide)

theorem c2b3ccc24c052a696 : Universal (edge c3564e8a2ff90d1e2) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3564e8a2ff90d1e2))).get ([ca632015a6133f229] : List (PortOrder.Rule (edge c3564e8a2ff90d1e2))).get 34 17 (by decide) (by decide) (by decide)

theorem c821b96bf1cae703f : Universal (edge c7c5cfcdfb444ed7e) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7c5cfcdfb444ed7e))).get ([cb4ff76125d1b9948] : List (PortOrder.Rule (edge c7c5cfcdfb444ed7e))).get 36 18 (by decide) (by decide) (by decide)

theorem cd46f6c6ee6249b62 : Universal (edge c924c6905200f49b6) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c924c6905200f49b6))).get ([c84fb2153394c5cce] : List (PortOrder.Rule (edge c924c6905200f49b6))).get 38 19 (by decide) (by decide) (by decide)

theorem c7ae8d8ef2c375bcd : Universal (edge c6a2505fd8347b53d) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6a2505fd8347b53d))).get ([cce69e37820841500, c95f7fa67a43b10cf] : List (PortOrder.Rule (edge c6a2505fd8347b53d))).get 29 14 (by decide) (by decide) (by decide)

theorem ce6782559acfe7ef8 : Universal (edge c74a89c2130a2cebe) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c74a89c2130a2cebe))).get ([c9322a9ffc01abcc9, c7f042a9abddaeff9] : List (PortOrder.Rule (edge c74a89c2130a2cebe))).get 31 15 (by decide) (by decide) (by decide)

theorem c832f928b6c1f9ad1 : Universal (edge c0533278434fd05f6) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0533278434fd05f6))).get ([cc94fcaeb0d6dc491, ca7a153950851b71a] : List (PortOrder.Rule (edge c0533278434fd05f6))).get 33 16 (by decide) (by decide) (by decide)

theorem c8236976064846e0e : Universal (edge c95fd789c73e6c4f5) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c95fd789c73e6c4f5))).get ([cf5c1dfbb18cc9cb2, cdfc3549dd785fae5] : List (PortOrder.Rule (edge c95fd789c73e6c4f5))).get 35 17 (by decide) (by decide) (by decide)

theorem c208151efb4529636 : Universal (edge ce8f620db5965659d) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce8f620db5965659d))).get ([cb6c0a03226a61e8a, c66fd5d8aeed3d24f] : List (PortOrder.Rule (edge ce8f620db5965659d))).get 37 18 (by decide) (by decide) (by decide)

theorem cd4ed1bcbb8f67290 : Universal (edge c0ef42ca3694f29f9) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0ef42ca3694f29f9))).get ([caf8251dfd692d005, c21092fb519fdbe24] : List (PortOrder.Rule (edge c0ef42ca3694f29f9))).get 31 15 (by decide) (by decide) (by decide)

theorem c826ed7a6ef953559 : Universal (edge c6d63455a57197dee) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6d63455a57197dee))).get ([c541ce2f8f5230418, c83ed66eafd2d253f] : List (PortOrder.Rule (edge c6d63455a57197dee))).get 33 16 (by decide) (by decide) (by decide)

theorem c8195fc9a0fed1048 : Universal (edge c7aa7baec3b9ea8af) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7aa7baec3b9ea8af))).get ([c30a9bebe6722af31, cc308eab9be691547] : List (PortOrder.Rule (edge c7aa7baec3b9ea8af))).get 35 17 (by decide) (by decide) (by decide)

theorem c46c8df760a141fbe : Universal (edge ce3d354c138ba9da7) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce3d354c138ba9da7))).get ([cd0c3dc5bc52af554, c6e24c4a05bfea575] : List (PortOrder.Rule (edge ce3d354c138ba9da7))).get 33 16 (by decide) (by decide) (by decide)

theorem c7d2aff348acaad66 : Universal (edge c160cdfa81d2812f6) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c160cdfa81d2812f6))).get ([cef3e74182276a0a6] : List (PortOrder.Rule (edge c160cdfa81d2812f6))).get 28 14 (by decide) (by decide) (by decide)

theorem c5c1b23c09edcdb3c : Universal (edge ccd912e9f64b84113) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccd912e9f64b84113))).get ([c8b65bdf1566f3b77] : List (PortOrder.Rule (edge ccd912e9f64b84113))).get 32 16 (by decide) (by decide) (by decide)

theorem c30368292e664535d : Universal (edge cb13e5202c536c143) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb13e5202c536c143))).get ([c809396792ff69eea] : List (PortOrder.Rule (edge cb13e5202c536c143))).get 34 17 (by decide) (by decide) (by decide)

theorem c0b01857a7bd83bdf : Universal (edge c737ef8019f92b6b7) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c737ef8019f92b6b7))).get ([c83f9d70bd38c9ab8] : List (PortOrder.Rule (edge c737ef8019f92b6b7))).get 36 18 (by decide) (by decide) (by decide)

theorem c656552341d643cd4 : Universal (edge c49a5bc18cccad98f) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c49a5bc18cccad98f))).get ([cd090b7ddb0e2426b] : List (PortOrder.Rule (edge c49a5bc18cccad98f))).get 38 19 (by decide) (by decide) (by decide)

def c680aef2ff5228916 : Rule (edge c1355ea1408863d94) :=
  labelled_rule c1355ea1408863d94 cbe62825f1a88a9b2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c945b587d7939dc0a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca904f6e82c217efe : Rule (edge cf4d6ea2db44ccdda) :=
  labelled_rule cf4d6ea2db44ccdda c506505ea77394bb5 cbddc3424d26a0cc1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c132e1fd76e68e486) (by decide) (by decide)

def ceee4d48a4e579488 : Rule (edge c78b721f47b808145) :=
  labelled_rule c78b721f47b808145 cce23e06ab78e5a3c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c9b488b6993484434) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c55c1ed3dd5d2c3de : Rule (edge c349405e86a050fcc) :=
  labelled_rule c349405e86a050fcc c98dc45f0116ddbf2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @ce2a95e056d7eaa5d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf754926077ac1ba8 : Universal (edge c585c15bac3680d99) 13 :=
  by_window ([c04575e7d267a0233, c15ed601cf0bf9a08] : List (Rule (edge c585c15bac3680d99))).get 13 5 0 (by decide) (by decide)

def c152a19abad55205b : Rule (edge c46135fe1b943745f) :=
  labelled_rule c46135fe1b943745f c2fdafbb5e313fc9a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cada3e6b53e8087f5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2a16b0ccd7fd88db : Universal (edge caa857aac952a0200) 19 :=
  combine_pieces caa857aac952a0200 c83ff3929a3dc0067 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @c6b6d77a3a7fa65e5) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c1e4dd1594b48093f : Universal (edge c840680501d85e61d) 16 :=
  by_window ([c1907841fbe1719e9, c0c1084a522c02e92] : List (Rule (edge c840680501d85e61d))).get 16 6 0 (by decide) (by decide)

def cba23e1d8fb2a1308 : Rule (edge c038e5862fd5ab00c) :=
  labelled_rule c038e5862fd5ab00c c318e866e782d32cc c83ff3929a3dc0067 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @cdc2b1b079392c4a9) (by exact @c6b6d77a3a7fa65e5) (by decide) (by decide)

def ca1e4d107c27774b4 : Rule (edge cea625ee6940a3e86) :=
  labelled_rule cea625ee6940a3e86 cfa4eb31b5252da66 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @cacd96531084c41ba) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce4fc53a0ae7a3b88 : Rule (edge cdb19de6beed30712) :=
  labelled_rule cdb19de6beed30712 c333a878e83ea8d96 c83ff3929a3dc0067 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @c6b6d77a3a7fa65e5) (by decide) (by decide)

def cf6501c422ecc3b86 : Rule (edge c75301e01575d7c3c) :=
  labelled_rule c75301e01575d7c3c cb8758807ca64094d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cd7286b686ba16ae5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf061721f7f68bde4 : Rule (edge c7cea9db0cbf49de0) :=
  labelled_rule c7cea9db0cbf49de0 cd30010ac453eb5ff c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c5dfa20511276b3a3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c18f8b3f3e77f1e51 : Universal (edge ca8d86b780cd73e3d) 15 :=
  by_window ([cb00eaff5568f1a5d, cc1bc898a4ffecfe1, c6f14d0d6230566a0] : List (Rule (edge ca8d86b780cd73e3d))).get 15 1 7 (by decide) (by decide)

def c927b75bb1175b2eb : Rule (edge c7cea9db0cbf49de0) :=
  labelled_rule c7cea9db0cbf49de0 c318e866e782d32cc c2d130bf4ea88cfed ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @cdc2b1b079392c4a9) (by exact @c6d32b1fbc2ceed17) (by decide) (by decide)

def ceb5ed63b13556529 : Rule (edge ce261153831f5aefb) :=
  labelled_rule ce261153831f5aefb cd502d623f7cbe1a1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cbd66e2ca7563c10d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0b87fdc4cd6a711a : Universal (edge cab00bb12f0a2f953) 15 :=
  LeafCertificates.relabel cab00bb12f0a2f953 c2d130bf4ea88cfed ([0, 1, 2, 3, 5, 6, 7, 8, 9, 4]).get false (by decide) (by decide) (by exact @c6d32b1fbc2ceed17) (by decide)

def ce33cfd251ffa332e : Rule (edge cecff3dfac1a3f552) :=
  labelled_rule cecff3dfac1a3f552 c166d49ded61963ea c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c32c1e9309a7173a3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccdb6483f510ee6eb : Rule (edge c9609221f639ccdb3) :=
  labelled_rule c9609221f639ccdb3 c318e866e782d32cc cf69b0f820ea9885f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @cdc2b1b079392c4a9) (by exact @cbf048e329767f28e) (by decide) (by decide)

def c2b81eddf53094a50 : Rule (edge c4a06acd45ac1343c) :=
  labelled_rule c4a06acd45ac1343c c0394d8fc2e2a98c5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c6883bc0093af4503) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce63e3fae3e63af72 : Universal (edge cbcc88beb61de3bf5) 19 :=
  by_window ([caa8082d0dda9cf9d, cad9015a0f666816b] : List (Rule (edge cbcc88beb61de3bf5))).get 19 5 0 (by decide) (by decide)

def c1c3e1957dd67e987 : Rule (edge c60ecea8afd8ae37e) :=
  labelled_rule c60ecea8afd8ae37e c333a878e83ea8d96 cf69b0f820ea9885f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @cbf048e329767f28e) (by decide) (by decide)

theorem c14da4faa9d2368d6 : Universal (edge caf87662ee7cf6ddd) 24 :=
  ScoreSeed.by_scores ([c98734804e3edf3db, c2b27fbc38cd712d1, c0c80ecd9be4289f5] : List (Rule (edge caf87662ee7cf6ddd))).get 24 8 13 (by decide) (PortOrder.turn_middle (D:=edge caf87662ee7cf6ddd) (E:=edge c903b76d1f870c392) (by decide) c064d20a542de954d (by decide))

theorem c6f9cf024f47c78c7 : Universal (edge cffafb39b6cd3dcfb) 24 := by
  intro V _ R law room; exact single c7f034453a5110bdf R law (by change 24≤_; omega)

theorem c37457170bd37eb5e : Universal (edge c9af1b1b8bc3b5236) 26 := by
  intro V _ R law room; exact single c16013300395b7a07 R law (by change 26≤_; omega)

noncomputable def c3d49f0a100fe58b8 : PortOrder.Rule (edge c8c5269fc4b88336b) :=
  PortOrder.labelled c8c5269fc4b88336b (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8c5269fc4b88336b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c688c984540ec3ebe : PortOrder.Rule (edge cd6e9e2628121ea44) :=
  PortOrder.labelled cd6e9e2628121ea44 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd6e9e2628121ea44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6f64ef4df0020586 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c196cf15966f7551c : PortOrder.Rule (edge c797193b3c0e429ae) :=
  PortOrder.labelled c797193b3c0e429ae (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c797193b3c0e429ae.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c6f64ef4df0020586 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8be61bf965158544 : PortOrder.Rule (edge c0a6df7544a2ba919) :=
  PortOrder.labelled c0a6df7544a2ba919 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0a6df7544a2ba919.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c6f64ef4df0020586 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c60bba0289295eaa0 : PortOrder.Rule (edge c8583e65daef54aa6) :=
  PortOrder.labelled c8583e65daef54aa6 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8583e65daef54aa6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c6f64ef4df0020586 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c90759bc80ec14626 : PortOrder.Rule (edge cadac98f54b7943b6) :=
  PortOrder.labelled cadac98f54b7943b6 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cadac98f54b7943b6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c6f64ef4df0020586 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc06343ca72a22108 : PortOrder.Rule (edge c718630671c5c02c3) :=
  PortOrder.labelled c718630671c5c02c3 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c718630671c5c02c3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c6f64ef4df0020586 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cee7a6843a72cf1dc : PortOrder.Rule (edge ca8686ef9dfeb4106) :=
  PortOrder.labelled ca8686ef9dfeb4106 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c6f64ef4df0020586 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8686ef9dfeb4106.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c6f64ef4df0020586 c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0021d7c1b4e62491 : PortOrder.Rule (edge c7738d53ab22aa331) :=
  PortOrder.labelled c7738d53ab22aa331 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7738d53ab22aa331.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1d6fc0437b8224df c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce12d0f803c06e060 : PortOrder.Rule (edge c7738d53ab22aa331) :=
  PortOrder.labelled c7738d53ab22aa331 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    cc0fc771de6f09444 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7738d53ab22aa331.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (cc0fc771de6f09444 e.1) (cc0fc771de6f09444 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6c55c5732cb3b5d3 : PortOrder.Rule (edge cd40e58c98864cb87) :=
  PortOrder.labelled cd40e58c98864cb87 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c629ea0ade94fd5d8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd40e58c98864cb87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (c629ea0ade94fd5d8 e.1) (c629ea0ade94fd5d8 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c79eb8f2b21373506 : PortOrder.Rule (edge c1a282c2b92837fa7) :=
  PortOrder.labelled c1a282c2b92837fa7 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c20d2d55bc97abfc6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1a282c2b92837fa7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (c20d2d55bc97abfc6 e.1) (c20d2d55bc97abfc6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c179134b06d283954 : PortOrder.Rule (edge cf78e1bfd80b6b74f) :=
  PortOrder.labelled cf78e1bfd80b6b74f (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    caab46ac742a48dd2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf78e1bfd80b6b74f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (caab46ac742a48dd2 e.1) (caab46ac742a48dd2 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5cb1a25a6c1cc4c2 : PortOrder.Rule (edge c78017daa0b9d4c96) :=
  PortOrder.labelled c78017daa0b9d4c96 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c91b65e92209728d8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c78017daa0b9d4c96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (c91b65e92209728d8 e.1) (c91b65e92209728d8 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c791d09b046c0d51b : PortOrder.Rule (edge c83c8d1e62f3eb7ec) :=
  PortOrder.labelled c83c8d1e62f3eb7ec (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7f13429e1eb0beed c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7f13429e1eb0beed c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0659eced263881d7) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c83c8d1e62f3eb7ec.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7f13429e1eb0beed c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccd90d50dcfb914ef : PortOrder.Rule (edge c83c8d1e62f3eb7ec) :=
  PortOrder.labelled c83c8d1e62f3eb7ec (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    cac97712854386552 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c83c8d1e62f3eb7ec.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (cac97712854386552 e.1) (cac97712854386552 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c220e5060b9002851 : PortOrder.Rule (edge ce4b1d279fc56f84a) :=
  PortOrder.labelled ce4b1d279fc56f84a (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    ca93603d9853213ae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce4b1d279fc56f84a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c6f64ef4df0020586 c506505ea77394bb5) p)) (ca93603d9853213ae e.1) (ca93603d9853213ae e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce90b724be1c87f86 : PortOrder.Rule (edge cc3ca20434379fa64) :=
  PortOrder.labelled cc3ca20434379fa64 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c23feff7aacc8a41e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc3ca20434379fa64.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) p)) (c23feff7aacc8a41e e.1) (c23feff7aacc8a41e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf97a867c705b6922 : PortOrder.Rule (edge c30417d2bc3578ae5) :=
  PortOrder.labelled c30417d2bc3578ae5 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c8c0c4511cfc19abb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c30417d2bc3578ae5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) p)) (c8c0c4511cfc19abb e.1) (c8c0c4511cfc19abb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c216b0604c989ae46 : PortOrder.Rule (edge c3afa68dbc25c128a) :=
  PortOrder.labelled c3afa68dbc25c128a (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c2b68b89eb7333d3f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3afa68dbc25c128a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) p)) (c2b68b89eb7333d3f e.1) (c2b68b89eb7333d3f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c44ce270e363f28ab : PortOrder.Rule (edge ca54ce5a1966141bc) :=
  PortOrder.labelled ca54ce5a1966141bc (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c3bbbd624604789ff (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca54ce5a1966141bc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) p)) (c3bbbd624604789ff e.1) (c3bbbd624604789ff e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c9787fc7b93e6a0b6 : Universal (edge ced58d5cad9915b76) 17 :=
  combine_pieces ced58d5cad9915b76 c950e2680d78b690a c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c36c912e33654c194) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

noncomputable def cc236cd1d781a787c : PortOrder.Rule (edge c9dc831f8650a4003) :=
  PortOrder.labelled c9dc831f8650a4003 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c9ddae77dac50d9dd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9dc831f8650a4003.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c6f64ef4df0020586 c506505ea77394bb5) p)) (c9ddae77dac50d9dd e.1) (c9ddae77dac50d9dd e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3d83e897fb43ea7e : PortOrder.Rule (edge cd009f5cd230d9bf1) :=
  PortOrder.labelled cd009f5cd230d9bf1 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c3e2689b6a8442b32 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd009f5cd230d9bf1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) p)) (c3e2689b6a8442b32 e.1) (c3e2689b6a8442b32 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cea9b5525c63d06bd : PortOrder.Rule (edge ceec4223cbbf17487) :=
  PortOrder.labelled ceec4223cbbf17487 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c59a0fda52ed0dbd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceec4223cbbf17487.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) p)) (c59a0fda52ed0dbd0 e.1) (c59a0fda52ed0dbd0 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf7a77dbcbf8599a9 : PortOrder.Rule (edge c77f8d099961a63e4) :=
  PortOrder.labelled c77f8d099961a63e4 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    c8abb6d195fd917c1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c77f8d099961a63e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c6f64ef4df0020586 c506505ea77394bb5) p)) (c8abb6d195fd917c1 e.1) (c8abb6d195fd917c1 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c38d3eb2dab1ad254 : PortOrder.Rule (edge c78c42d77b2016d81) :=
  PortOrder.labelled c78c42d77b2016d81 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c6f64ef4df0020586 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c6f64ef4df0020586 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c06ac7ad12c46753d) (by exact @c7227043c9b76d235))
    cfaccca23526c6558 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c78c42d77b2016d81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c6f64ef4df0020586 c506505ea77394bb5) p)) (cfaccca23526c6558 e.1) (cfaccca23526c6558 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c11b1106ce62f8266 : Rule (edge cadcae52664f8a659) :=
  labelled_rule cadcae52664f8a659 c1d6fc0437b8224df c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0319eabae975715f : Rule (edge c06c78146e8aaafc0) :=
  labelled_rule c06c78146e8aaafc0 cf3c188ce8aa449b1 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cd6d36908daae9849) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5e8af3d832811ca0 : Rule (edge c176190d17fc169f3) :=
  labelled_rule c176190d17fc169f3 c3cdd7aa7a7b9d512 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c57797312344633e1) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cdb0c92cfb6ba82a7 : PortOrder.Rule (edge c6cd4bdcdadca715a) :=
  PortOrder.labelled c6cd4bdcdadca715a (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c1d6fc0437b8224df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6cd4bdcdadca715a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1d6fc0437b8224df c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c499948f5fffb20bc : PortOrder.Rule (edge cdf473adef95a5ec6) :=
  PortOrder.labelled cdf473adef95a5ec6 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c1d6fc0437b8224df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdf473adef95a5ec6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1d6fc0437b8224df c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c117fda49e8101ad2 : PortOrder.Rule (edge caf8f203929faefaf) :=
  PortOrder.labelled caf8f203929faefaf (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c1d6fc0437b8224df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caf8f203929faefaf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1d6fc0437b8224df c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c270e52d9e5424fbf : PortOrder.Rule (edge c440b4ff571c7730c) :=
  PortOrder.labelled c440b4ff571c7730c (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c440b4ff571c7730c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1d6fc0437b8224df c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2f47e10e88fba3fd : PortOrder.Rule (edge ccffe139a17f9ece9) :=
  PortOrder.labelled ccffe139a17f9ece9 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccffe139a17f9ece9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1d6fc0437b8224df c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb1926811e6c94987 : PortOrder.Rule (edge c733d430da75a704e) :=
  PortOrder.labelled c733d430da75a704e (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c925c61d7e8519347 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c925c61d7e8519347 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cac46ff77e77aa87b) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c733d430da75a704e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c925c61d7e8519347 c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c654837266d02a925 : PortOrder.Rule (edge c733d430da75a704e) :=
  PortOrder.labelled c733d430da75a704e (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c733d430da75a704e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c44f13fbfc521d3d7 : PortOrder.Rule (edge cadb00f671d61aa32) :=
  PortOrder.labelled cadb00f671d61aa32 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c359873a4c135748c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cadb00f671d61aa32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) p)) (c359873a4c135748c e.1) (c359873a4c135748c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb6cadd266e73190c : PortOrder.Rule (edge c0765165e4b16ef1d) :=
  PortOrder.labelled c0765165e4b16ef1d (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c37acdaefb315426a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0765165e4b16ef1d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) p)) (c37acdaefb315426a e.1) (c37acdaefb315426a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c43a9353487e6ec54 : PortOrder.Rule (edge cc9a5027ac077d291) :=
  PortOrder.labelled cc9a5027ac077d291 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c27fdfe6dc3d74611 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc9a5027ac077d291.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) p)) (c27fdfe6dc3d74611 e.1) (c27fdfe6dc3d74611 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf2883204ae3ec7af : PortOrder.Rule (edge c0f4e73c5ad79ae27) :=
  PortOrder.labelled c0f4e73c5ad79ae27 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c1595ab535598e004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0f4e73c5ad79ae27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c1d6fc0437b8224df c506505ea77394bb5) p)) (c1595ab535598e004 e.1) (c1595ab535598e004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c74d4614af0c1ea43 : PortOrder.Rule (edge c39ba9cb734630c30) :=
  PortOrder.labelled c39ba9cb734630c30 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c39ba9cb734630c30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c34f1f90540f41439 : PortOrder.Rule (edge c15e951b39d51184b) :=
  PortOrder.labelled c15e951b39d51184b (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    ca44f9bdfcec4f609 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c15e951b39d51184b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5) p)) (ca44f9bdfcec4f609 e.1) (ca44f9bdfcec4f609 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c07557cde7de554a5 : PortOrder.Rule (edge c78bdbf1e81a6e530) :=
  PortOrder.labelled c78bdbf1e81a6e530 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c74518037297dbe4a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c78bdbf1e81a6e530.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1d6fc0437b8224df c506505ea77394bb5) p)) (c74518037297dbe4a e.1) (c74518037297dbe4a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce1cc843f5da91c0b : PortOrder.Rule (edge c283ca23b3d22ba35) :=
  PortOrder.labelled c283ca23b3d22ba35 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1d6fc0437b8224df c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c1d6fc0437b8224df c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c77512837ab54ca75) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c283ca23b3d22ba35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1d6fc0437b8224df c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c5ae424596b4b3ffd : Rule (edge c39d97fca582cb076) :=
  labelled_rule c39d97fca582cb076 c61f7667dd20d950e c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c2cf385cefd03d514) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf98ec00032e709e8 : Rule (edge cb37a94d70b64f391) :=
  labelled_rule cb37a94d70b64f391 ce8b04d2761e731f7 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cf821be96869fb676) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ca313e7e3325e1fd5 : PortOrder.Rule (edge c46b9fdc3a5cbebfb) :=
  PortOrder.labelled c46b9fdc3a5cbebfb (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c46b9fdc3a5cbebfb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc335d8a851d37bc1 : PortOrder.Rule (edge c5bbfc860a9fee6b4) :=
  PortOrder.labelled c5bbfc860a9fee6b4 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5bbfc860a9fee6b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1570293770b20007 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdf3c2ff13bf5aaaa : PortOrder.Rule (edge ccaacb2dec8e72cb4) :=
  PortOrder.labelled ccaacb2dec8e72cb4 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccaacb2dec8e72cb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1570293770b20007 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c41e0aef908db8ad8 : PortOrder.Rule (edge c4306416c06b002ee) :=
  PortOrder.labelled c4306416c06b002ee (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4306416c06b002ee.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1570293770b20007 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c00f0b84b71293e15 : PortOrder.Rule (edge c68ef455f8b1a34e0) :=
  PortOrder.labelled c68ef455f8b1a34e0 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c68ef455f8b1a34e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1570293770b20007 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc1b21328e9257b0c : PortOrder.Rule (edge ce41a9d091c38e6d1) :=
  PortOrder.labelled ce41a9d091c38e6d1 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce41a9d091c38e6d1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1570293770b20007 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2128cfa2a7f797f8 : PortOrder.Rule (edge ccd9c7160e087cb55) :=
  PortOrder.labelled ccd9c7160e087cb55 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccd9c7160e087cb55.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c1570293770b20007 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccb14f24a8ba2bc57 : PortOrder.Rule (edge c895485ff7e1ffaeb) :=
  PortOrder.labelled c895485ff7e1ffaeb (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c1570293770b20007 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c895485ff7e1ffaeb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c1570293770b20007 c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb872747042642ade : PortOrder.Rule (edge c32d6cf5ecb249391) :=
  PortOrder.labelled c32d6cf5ecb249391 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c6bea9586df354b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c32d6cf5ecb249391.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6bea9586df354b61 c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb045d3f94426c356 : PortOrder.Rule (edge c32d6cf5ecb249391) :=
  PortOrder.labelled c32d6cf5ecb249391 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c32d6cf5ecb249391.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccf1d78d4f1047f7b : PortOrder.Rule (edge c41443124a8848f1f) :=
  PortOrder.labelled c41443124a8848f1f (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd247ff861f93628a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd247ff861f93628a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c431ae68aff4ed10f) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41443124a8848f1f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd247ff861f93628a c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9e8adc360a7dfc83 : PortOrder.Rule (edge c41443124a8848f1f) :=
  PortOrder.labelled c41443124a8848f1f (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c359873a4c135748c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41443124a8848f1f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (c359873a4c135748c e.1) (c359873a4c135748c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c815cb37553df4f3c : PortOrder.Rule (edge c142faca0aae5e590) :=
  PortOrder.labelled c142faca0aae5e590 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c19e16d14ec7a1304 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c19e16d14ec7a1304 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c61a1857083a87c29) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c142faca0aae5e590.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c19e16d14ec7a1304 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c08611686f175c5ea : PortOrder.Rule (edge c142faca0aae5e590) :=
  PortOrder.labelled c142faca0aae5e590 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c37acdaefb315426a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c142faca0aae5e590.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (c37acdaefb315426a e.1) (c37acdaefb315426a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c268d0f2f95b15368 : PortOrder.Rule (edge ca26321a3df73c16a) :=
  PortOrder.labelled ca26321a3df73c16a (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca98baeb3e9c05df7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca98baeb3e9c05df7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c28ba776248c2e7f8) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca26321a3df73c16a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca98baeb3e9c05df7 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce51c444b1525dfff : PortOrder.Rule (edge ca26321a3df73c16a) :=
  PortOrder.labelled ca26321a3df73c16a (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c27fdfe6dc3d74611 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca26321a3df73c16a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (c27fdfe6dc3d74611 e.1) (c27fdfe6dc3d74611 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6c65520776b61884 : PortOrder.Rule (edge c7599cc4ba1065458) :=
  PortOrder.labelled c7599cc4ba1065458 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd9b28ea72dd2c2d5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd9b28ea72dd2c2d5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9596192c29381d23) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7599cc4ba1065458.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd9b28ea72dd2c2d5 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cafaae0d4ecc224d8 : PortOrder.Rule (edge c7599cc4ba1065458) :=
  PortOrder.labelled c7599cc4ba1065458 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c1595ab535598e004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7599cc4ba1065458.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (c1595ab535598e004 e.1) (c1595ab535598e004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7cbc9d412b4d2c87 : PortOrder.Rule (edge c4f42cee5fec65978) :=
  PortOrder.labelled c4f42cee5fec65978 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8d835640c284842a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c8d835640c284842a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce73ecae1f50d9be3) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f42cee5fec65978.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8d835640c284842a c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc27d7d58aafccd35 : PortOrder.Rule (edge c4f42cee5fec65978) :=
  PortOrder.labelled c4f42cee5fec65978 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c32726cface34934a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f42cee5fec65978.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (c32726cface34934a e.1) (c32726cface34934a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9626e1349a475c61 : PortOrder.Rule (edge c780109b73ff0f0d0) :=
  PortOrder.labelled c780109b73ff0f0d0 (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    ca7fe2944198eecb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c780109b73ff0f0d0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c1570293770b20007 c506505ea77394bb5) p)) (ca7fe2944198eecb9 e.1) (ca7fe2944198eecb9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c27947a3600623b69 : PortOrder.Rule (edge c8173fd9c54e53962) :=
  PortOrder.labelled c8173fd9c54e53962 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4b776eeeca65a302 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4b776eeeca65a302 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c4f23467bc4ae6117) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8173fd9c54e53962.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4b776eeeca65a302 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccf2b89f7c2b6c08c : PortOrder.Rule (edge c8173fd9c54e53962) :=
  PortOrder.labelled c8173fd9c54e53962 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8173fd9c54e53962.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb3eb4f1ba21dc96f : PortOrder.Rule (edge c8ac280b21b7d5dca) :=
  PortOrder.labelled c8ac280b21b7d5dca (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c291955c65a44cf2e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c291955c65a44cf2e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c05207a3ac445dc13) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8ac280b21b7d5dca.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c291955c65a44cf2e c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1651c68b05a734cf : PortOrder.Rule (edge c8ac280b21b7d5dca) :=
  PortOrder.labelled c8ac280b21b7d5dca (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    ca44f9bdfcec4f609 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8ac280b21b7d5dca.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) p)) (ca44f9bdfcec4f609 e.1) (ca44f9bdfcec4f609 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8cb94914b2ff4133 : PortOrder.Rule (edge cb69229bbc3ee94f9) :=
  PortOrder.labelled cb69229bbc3ee94f9 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb54beeb3a5dafc85 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb54beeb3a5dafc85 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7ea8adb76de55a81) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb69229bbc3ee94f9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb54beeb3a5dafc85 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3628cfadbccd3683 : PortOrder.Rule (edge cb69229bbc3ee94f9) :=
  PortOrder.labelled cb69229bbc3ee94f9 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c74518037297dbe4a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb69229bbc3ee94f9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) p)) (c74518037297dbe4a e.1) (c74518037297dbe4a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7a3b1563946981be : PortOrder.Rule (edge c424245a2a9daafef) :=
  PortOrder.labelled c424245a2a9daafef (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c19311084e9b11255 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c424245a2a9daafef.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) p)) (c19311084e9b11255 e.1) (c19311084e9b11255 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c50fe47f7253681bc : Universal (edge c6d657c8a5814c89c) 17 :=
  combine_pieces c6d657c8a5814c89c c950e2680d78b690a ce694b353eee15917 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c36c912e33654c194) (by exact @c95041e7cf40f304b) (by decide) (by decide)

noncomputable def c120448e26787dc8c : PortOrder.Rule (edge cd02511b377cfa42c) :=
  PortOrder.labelled cd02511b377cfa42c (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c0a279989f17ffae6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd02511b377cfa42c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c1570293770b20007 c506505ea77394bb5) p)) (c0a279989f17ffae6 e.1) (c0a279989f17ffae6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc9ccaf676c97b7e1 : PortOrder.Rule (edge cc17a3c9e3a692983) :=
  PortOrder.labelled cc17a3c9e3a692983 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c32b7146e12cd6520 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c32b7146e12cd6520 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c32b22754a90eda86) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc17a3c9e3a692983.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c32b7146e12cd6520 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c88b573c3fcfb088d : PortOrder.Rule (edge cc17a3c9e3a692983) :=
  PortOrder.labelled cc17a3c9e3a692983 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c1570293770b20007 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc17a3c9e3a692983.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

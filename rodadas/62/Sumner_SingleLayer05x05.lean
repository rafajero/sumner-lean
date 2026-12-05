import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x10
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x04
import Sumner_SingleLayer04x08
import Sumner_SingleLayer04x09

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c76a9c2c39615f0d4 : Universal (edge ce1daafc04638c91e) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce1daafc04638c91e))).get ([c22e5d055a4d51461] : List (PortOrder.Rule (edge ce1daafc04638c91e))).get 38 19 (by decide) (by decide) (by decide)

theorem cd389d1f75cca14fe : Universal (edge ca34e27330770ff79) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca34e27330770ff79))).get ([cb80d44433d790d61] : List (PortOrder.Rule (edge ca34e27330770ff79))).get 40 20 (by decide) (by decide) (by decide)

theorem c7a3f4b2d04504b43 : Universal (edge c08f5a3ce9f67f257) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c08f5a3ce9f67f257))).get ([cccbdcb2462b41dc9] : List (PortOrder.Rule (edge c08f5a3ce9f67f257))).get 42 21 (by decide) (by decide) (by decide)

theorem cb8207393f57582fd : Universal (edge c1544a59d58b56272) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1544a59d58b56272))).get ([c335180989f4d44c3, cabf56ac4751abdba] : List (PortOrder.Rule (edge c1544a59d58b56272))).get 29 14 (by decide) (by decide) (by decide)

theorem c1ebde447582e531b : Universal (edge cea359cfd37482a3b) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cea359cfd37482a3b))).get ([ce20f3015ec2d3b49, c622fcd306ce4fb3d] : List (PortOrder.Rule (edge cea359cfd37482a3b))).get 31 15 (by decide) (by decide) (by decide)

theorem ce73a7ec5ebc9799b : Universal (edge c673fff120bb3a9f5) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c673fff120bb3a9f5))).get ([c3135884a65e135c4, c217d594adf11f7e4] : List (PortOrder.Rule (edge c673fff120bb3a9f5))).get 33 16 (by decide) (by decide) (by decide)

theorem c1e5fd12878dffc3d : Universal (edge ceeb38010a9862a73) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ceeb38010a9862a73))).get ([c0dabd1ca996f74dd, c16ad1ea8227a21b9] : List (PortOrder.Rule (edge ceeb38010a9862a73))).get 35 17 (by decide) (by decide) (by decide)

theorem c622f660aee7c5715 : Universal (edge cf7bd692f27dcc8e8) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf7bd692f27dcc8e8))).get ([c626d7adf165f3bec, c40163cc4a05f546d] : List (PortOrder.Rule (edge cf7bd692f27dcc8e8))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c3f07935b33ce67f6 : PortOrder.Rule (edge c292016168a2c29c8) :=
  PortOrder.labelled c292016168a2c29c8 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbc84999b387786a0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbc84999b387786a0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf37cfec03b7848f4) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c292016168a2c29c8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbc84999b387786a0 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8a6eea03c6185165 : Universal (edge c27ad5152b96c8df4) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c27ad5152b96c8df4))).get ([c9757ff6fb723717b, cc83c868e0d8b1655] : List (PortOrder.Rule (edge c27ad5152b96c8df4))).get 31 15 (by decide) (by decide) (by decide)

theorem cc263b9f22414654d : Universal (edge ce1232f0c84d7eea3) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce1232f0c84d7eea3))).get ([c1e1449da9a026a88, c1e5ec4489a2e0efe] : List (PortOrder.Rule (edge ce1232f0c84d7eea3))).get 33 16 (by decide) (by decide) (by decide)

theorem c9886a4abd67e0504 : Universal (edge ce81fff17a57676bd) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce81fff17a57676bd))).get ([c2be36ca4f1537591, c8496410f800b7b90] : List (PortOrder.Rule (edge ce81fff17a57676bd))).get 35 17 (by decide) (by decide) (by decide)

theorem ccb2aaa42f8450540 : Universal (edge c51ad7fbe80b3f230) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c51ad7fbe80b3f230))).get ([cf30464765954deff, cb51d1d025d1bd377] : List (PortOrder.Rule (edge c51ad7fbe80b3f230))).get 37 18 (by decide) (by decide) (by decide)

theorem c771701d278375738 : Universal (edge c7ea9ad12948a0992) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7ea9ad12948a0992))).get ([ca9af71e3ae159132, ca46da67ac4d8e2d1] : List (PortOrder.Rule (edge c7ea9ad12948a0992))).get 33 16 (by decide) (by decide) (by decide)

theorem ccde68e1cc95dc843 : Universal (edge cd769c8d1acd7e770) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd769c8d1acd7e770))).get ([c737a233bd1e865e5, cd0545d5e2eb7ac45] : List (PortOrder.Rule (edge cd769c8d1acd7e770))).get 35 17 (by decide) (by decide) (by decide)

theorem cfb4bf34222a19dc7 : Universal (edge cd2d252671ab4d7b4) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd2d252671ab4d7b4))).get ([cb67fedda592746ef, ce3bc36974ab7849c] : List (PortOrder.Rule (edge cd2d252671ab4d7b4))).get 37 18 (by decide) (by decide) (by decide)

theorem c293f8615d605075e : Universal (edge ca8655fbda6be9180) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca8655fbda6be9180))).get ([cbcb75887b4a36408, c200adecfdf03139a] : List (PortOrder.Rule (edge ca8655fbda6be9180))).get 35 17 (by decide) (by decide) (by decide)

theorem c9ee521601ee181b7 : Universal (edge cbbeb02c5b8ccac1c) 26 := by
  intro V _ R law room; exact single ccf4d0f58770c317f R law (by change 26≤_; omega)

theorem ce1e0d98e99e801bc : Universal (edge c1a48fe4be049ce87) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1a48fe4be049ce87))).get ([c12cb23d1b3d3cec8] : List (PortOrder.Rule (edge c1a48fe4be049ce87))).get 28 14 (by decide) (by decide) (by decide)

theorem cb41af22ef0d42d11 : Universal (edge c95d23abb66a733fe) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c95d23abb66a733fe))).get ([c7fb7e15f177dd402] : List (PortOrder.Rule (edge c95d23abb66a733fe))).get 32 16 (by decide) (by decide) (by decide)

theorem c37d8ef0e5eebf515 : Universal (edge c7af7f03ec116515c) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7af7f03ec116515c))).get ([c6606edd11ba193ca] : List (PortOrder.Rule (edge c7af7f03ec116515c))).get 34 17 (by decide) (by decide) (by decide)

theorem c028741b7b39ad98a : Universal (edge c8481a554cc676213) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8481a554cc676213))).get ([c22ebac6de3bbc54c] : List (PortOrder.Rule (edge c8481a554cc676213))).get 36 18 (by decide) (by decide) (by decide)

theorem cba50cad79fe07d18 : Universal (edge c00991c17944c1944) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c00991c17944c1944))).get ([ca8ec40ca5a9053eb] : List (PortOrder.Rule (edge c00991c17944c1944))).get 38 19 (by decide) (by decide) (by decide)

theorem c070b581dcc7cd586 : Universal (edge cb68b61fea7ac213e) 16 :=
  LeafCertificates.relabel cb68b61fea7ac213e c862c80419a7200aa ([4, 5, 6, 7, 8, 9, 10, 1, 0, 2, 3, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c5d9c70f270927f4f) (by decide)

theorem c241b1e250cba37a1 : Universal (edge cc36e7ec469c8ce58) 17 :=
  LeafCertificates.relabel cc36e7ec469c8ce58 c3f581db832506b50 ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1, 0, 2, 3, 15]).get false (by decide) (by decide) (by exact @cfc49e0c1c9e128ba) (by decide)

theorem c920568e0b0003a79 : Universal (edge c7c56ff812dce004e) 18 :=
  LeafCertificates.relabel c7c56ff812dce004e c6b9e3bf468a9f360 ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1, 0, 2, 3, 15, 16]).get false (by decide) (by decide) (by exact @c4cb24bce4e40e157) (by decide)

theorem c68a707cd42935da3 : Universal (edge c174aceab3f781c84) 19 :=
  LeafCertificates.relabel c174aceab3f781c84 c41d6648bd554aee2 ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1, 0, 2, 3, 15, 16, 17]).get false (by decide) (by decide) (by exact @ce4ce3e3141211a4b) (by decide)

def c33dfe7e054b3b2e2 : Rule (edge c6ea6dd7b134a038f) :=
  labelled_rule c6ea6dd7b134a038f c7d4f3d7b30a804de c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c621c350067b1f098) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca96aca591600e56f : Rule (edge c677ac3e389c03a6d) :=
  labelled_rule c677ac3e389c03a6d c333a878e83ea8d96 cd52239e3e762d89a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c92493bdd5e9fa777) (by decide) (by decide)

theorem ccac1476b6186734f : Universal (edge c4a1358a9acced07f) 10 :=
  combine_pieces c4a1358a9acced07f c6e1d40dd8538b2d3 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @c5c8d87e1077131ab) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c630f2410fa3b8621 : Rule (edge cd97eb8830bffe79c) :=
  labelled_rule cd97eb8830bffe79c c8a7d1bf74cb6ca8a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c05fafceea86cbecb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c29a404daced513a8 : Rule (edge c31841be84d2d363e) :=
  labelled_rule c31841be84d2d363e c4038fb9b25c265fd cd52239e3e762d89a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @c92493bdd5e9fa777) (by decide) (by decide)

theorem cf31f9fa67d7a8af5 : Universal (edge c960e560614157338) 19 :=
  by_window ([c80c56484af9df8e8, cae0c75a3f9d09c85, cb1c11b07d9d9c9a9] : List (Rule (edge c960e560614157338))).get 19 0 8 (by decide) (by decide)

def ce0e344f195830fef : Rule (edge c815d6c09dc03e3ff) :=
  labelled_rule c815d6c09dc03e3ff cf0ead15a6b06bf20 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @caa1adbaa05639fb0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2e3787d99ebf45d7 : Rule (edge c63b97bf6e1889c1d) :=
  labelled_rule c63b97bf6e1889c1d c23c160a343dda29e cd52239e3e762d89a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @c92493bdd5e9fa777) (by decide) (by decide)

theorem c3b59f5453347186c : Universal (edge c4fa8413019d93e59) 14 :=
  LeafCertificates.relabel c4fa8413019d93e59 c6b8612d6bbbb2348 ([0, 1, 4, 5, 6, 7, 8, 9, 10, 2, 3]).get false (by decide) (by decide) (by exact @c49ac340a88d5b2c5) (by decide)

theorem c891eaf7655915b29 : Universal (edge ccfe4a13144f1627c) 10 :=
  combine_pieces ccfe4a13144f1627c c6e1d40dd8538b2d3 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @c5c8d87e1077131ab) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c98b437cf9e4a9d5d : Universal (edge ca69f189206b8888b) 11 :=
  combine_pieces ca69f189206b8888b c394433831b5035d4 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @c3a2bd80c20d40ca5) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c8bdd212d0fff78aa : Universal (edge cfca8498dfd23eff6) 24 := by
  intro V _ R law room; exact single c1425aecd6a0777a4 R law (by change 24≤_; omega)

theorem c5fe630fae34e35e5 : Universal (edge c0c051f43ec7f2cb0) 26 := by
  intro V _ R law room; exact single c11b1accb538c90c3 R law (by change 26≤_; omega)

theorem c1fd673d42827fb25 : Universal (edge cc8036c6907187f91) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc8036c6907187f91))).get ([c7f274e0c5c13d0f1] : List (PortOrder.Rule (edge cc8036c6907187f91))).get 28 14 (by decide) (by decide) (by decide)

theorem c1b828326a56d83d7 : Universal (edge c5fd32b73282f0ab4) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5fd32b73282f0ab4))).get ([c905b0e682675a8ef] : List (PortOrder.Rule (edge c5fd32b73282f0ab4))).get 30 15 (by decide) (by decide) (by decide)

theorem c15f2e0802fead2ec : Universal (edge c342b600deb1975ba) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c342b600deb1975ba))).get ([cf684f4b840ed0c78] : List (PortOrder.Rule (edge c342b600deb1975ba))).get 32 16 (by decide) (by decide) (by decide)

theorem cb394bd65805a1275 : Universal (edge c42d640bd8b40706b) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c42d640bd8b40706b))).get ([ced0636f93caf45ab] : List (PortOrder.Rule (edge c42d640bd8b40706b))).get 34 17 (by decide) (by decide) (by decide)

theorem cc4f78c31ebab7fd1 : Universal (edge ce4c50454ca4ca2a7) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce4c50454ca4ca2a7))).get ([c605b5541e5ddfc07] : List (PortOrder.Rule (edge ce4c50454ca4ca2a7))).get 36 18 (by decide) (by decide) (by decide)

theorem c5ffa032d27a263b6 : Universal (edge c212e3827ff432f3f) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c212e3827ff432f3f))).get ([cf607e23225940a96] : List (PortOrder.Rule (edge c212e3827ff432f3f))).get 38 19 (by decide) (by decide) (by decide)

theorem c390c6a2dfbf7bbe1 : Universal (edge c6851d570041d049e) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6851d570041d049e))).get ([c9d8ebf21cd631135] : List (PortOrder.Rule (edge c6851d570041d049e))).get 40 20 (by decide) (by decide) (by decide)

theorem c64dfc4dcd3a68ad7 : Universal (edge c43f0ace5cc163fdf) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c43f0ace5cc163fdf))).get ([c9b6bb0f8389af813] : List (PortOrder.Rule (edge c43f0ace5cc163fdf))).get 42 21 (by decide) (by decide) (by decide)

theorem cc75706d8c04cd9ea : Universal (edge c6a1b9a36ef085ae1) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6a1b9a36ef085ae1))).get ([cc194e0fd2a6a8ee3, c9726c442905533f2] : List (PortOrder.Rule (edge c6a1b9a36ef085ae1))).get 29 14 (by decide) (by decide) (by decide)

theorem cb54fd44c65d91fe8 : Universal (edge cdba959febdba7b40) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdba959febdba7b40))).get ([ccf0675455fa8b1c8, cd812e9bd0a410190] : List (PortOrder.Rule (edge cdba959febdba7b40))).get 31 15 (by decide) (by decide) (by decide)

theorem c4b011b63156e8304 : Universal (edge c2dcad6a12c403055) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2dcad6a12c403055))).get ([cbe88d1f5b9fd7ccc, c147ef9f8d0af0ed8] : List (PortOrder.Rule (edge c2dcad6a12c403055))).get 33 16 (by decide) (by decide) (by decide)

theorem c3353a18cd88a2a6f : Universal (edge c368ec299e53aa12f) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c368ec299e53aa12f))).get ([c3d29124c00b33b7a, cd0bf779d1ca8fdfb] : List (PortOrder.Rule (edge c368ec299e53aa12f))).get 35 17 (by decide) (by decide) (by decide)

theorem cacc5dc7d3dccf3ac : Universal (edge c015fd325d38eaf6b) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c015fd325d38eaf6b))).get ([cbd4dc1eac826947a, c8ee1612f92a2e210] : List (PortOrder.Rule (edge c015fd325d38eaf6b))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c6efbd79680a39767 : PortOrder.Rule (edge c71f2298d0fbe79b2) :=
  PortOrder.labelled c71f2298d0fbe79b2 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ced01a567011fdf34 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ced01a567011fdf34 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5a5f8c13bd52bd7b) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c71f2298d0fbe79b2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ced01a567011fdf34 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c14a259eb0f2effa9 : Universal (edge cbbd100ca5a0cf24f) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbbd100ca5a0cf24f))).get ([cfe75300c301b9470, c765410c657da8f0a] : List (PortOrder.Rule (edge cbbd100ca5a0cf24f))).get 31 15 (by decide) (by decide) (by decide)

theorem cb41d93f655a85dc0 : Universal (edge cd867560336ad5946) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd867560336ad5946))).get ([cf08e547ba39d2fa9, c478aba2f01d430d7] : List (PortOrder.Rule (edge cd867560336ad5946))).get 33 16 (by decide) (by decide) (by decide)

theorem c0779c2419ba8319e : Universal (edge c8d5c6ffd1e9e23cf) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8d5c6ffd1e9e23cf))).get ([cb0084191f9090c16, ccc97ee05c2608de5] : List (PortOrder.Rule (edge c8d5c6ffd1e9e23cf))).get 35 17 (by decide) (by decide) (by decide)

theorem c509736682a99416b : Universal (edge ce416d0b553d2cb2d) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce416d0b553d2cb2d))).get ([c16d6903d5a0b5899, cbb3f8d346f3eacfa] : List (PortOrder.Rule (edge ce416d0b553d2cb2d))).get 37 18 (by decide) (by decide) (by decide)

theorem ceaebd29cdc9f4c22 : Universal (edge c948d408f09d69457) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c948d408f09d69457))).get ([cf3ab5486b250effe, c5c52c664952fd137] : List (PortOrder.Rule (edge c948d408f09d69457))).get 33 16 (by decide) (by decide) (by decide)

theorem c5b9dc2ad9d0ee5bf : Universal (edge c3a03b6f6a4ddfb6a) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3a03b6f6a4ddfb6a))).get ([c518ac97414e970fe, c9f8f6e2b099a61aa] : List (PortOrder.Rule (edge c3a03b6f6a4ddfb6a))).get 35 17 (by decide) (by decide) (by decide)

theorem cccb9210dea3f64e7 : Universal (edge c3afe4ba6184f970c) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3afe4ba6184f970c))).get ([c4001b767a6c8667e, c5ae6102f3439d268] : List (PortOrder.Rule (edge c3afe4ba6184f970c))).get 37 18 (by decide) (by decide) (by decide)

theorem c56a816ad6aaf6b09 : Universal (edge ce8384bc302da5a79) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce8384bc302da5a79))).get ([c6a70c84bc4ef6934, c58d23fb290d67077] : List (PortOrder.Rule (edge ce8384bc302da5a79))).get 35 17 (by decide) (by decide) (by decide)

theorem c1122ac9f22a43744 : Universal (edge cb4376c14f28d4ac9) 26 := by
  intro V _ R law room; exact single ce24dc02e488239f0 R law (by change 26≤_; omega)

theorem cb54ed2fcc12444d7 : Universal (edge c61ae6629c09b00d6) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c61ae6629c09b00d6))).get ([c96cb34226a67a79b] : List (PortOrder.Rule (edge c61ae6629c09b00d6))).get 28 14 (by decide) (by decide) (by decide)

theorem c94d401075259f23c : Universal (edge ca44bb3fcce5e5ba2) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca44bb3fcce5e5ba2))).get ([ce6f598973363b3a9] : List (PortOrder.Rule (edge ca44bb3fcce5e5ba2))).get 32 16 (by decide) (by decide) (by decide)

theorem c404593d64ecd9907 : Universal (edge c8ef3a1cf5abedb0d) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8ef3a1cf5abedb0d))).get ([ce5812f4ae5ce4147] : List (PortOrder.Rule (edge c8ef3a1cf5abedb0d))).get 34 17 (by decide) (by decide) (by decide)

theorem c5a0002a01d211de9 : Universal (edge c1b3b8d20b8ded873) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1b3b8d20b8ded873))).get ([c20c3151ba593b19e] : List (PortOrder.Rule (edge c1b3b8d20b8ded873))).get 36 18 (by decide) (by decide) (by decide)

theorem cb0693a855290d2e8 : Universal (edge ca1d4869f5545b1b5) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca1d4869f5545b1b5))).get ([c819465d2b512a0a4] : List (PortOrder.Rule (edge ca1d4869f5545b1b5))).get 38 19 (by decide) (by decide) (by decide)

theorem cecf8835f295e6432 : Universal (edge c36a4d4a55ef1598a) 16 :=
  LeafCertificates.relabel c36a4d4a55ef1598a cb2226a29fd814fff ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @cf260b803aae72223) (by decide)

theorem c6883f2553552c101 : Universal (edge c8b5f5c226e06da62) 17 :=
  LeafCertificates.relabel c8b5f5c226e06da62 c2d0468e1ee0af5cf ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15]).get false (by decide) (by decide) (by exact @ca94efde2bd14b8cd) (by decide)

theorem c75ee3e155ddec504 : Universal (edge cd3918bb4daf5fcb1) 18 :=
  LeafCertificates.relabel cd3918bb4daf5fcb1 c451f84c58a25ed1e ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16]).get false (by decide) (by decide) (by exact @cce5595a354655db6) (by decide)

theorem c93d7919058171521 : Universal (edge ce9e47d2e613acbf9) 19 :=
  LeafCertificates.relabel ce9e47d2e613acbf9 ccc19e248fea836b0 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8ef58886dd58f2ce) (by decide)

def cb38ab2be4c3d64fd : Rule (edge ccf714b9300b78dbc) :=
  labelled_rule ccf714b9300b78dbc c333a878e83ea8d96 cc8ae086107014b1b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @cb5f9bff65aff33bc) (by decide) (by decide)

theorem c4e84145613d3bf28 : Universal (edge ce0da7a33633f841c) 17 :=
  LeafCertificates.relabel ce0da7a33633f841c cfb9a7dac83d1f65e ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15]).get false (by decide) (by decide) (by exact @c59ccfd493d4aeba2) (by decide)

def c8ea414d214364b78 : Rule (edge cfc6df46976b11492) :=
  labelled_rule cfc6df46976b11492 c333a878e83ea8d96 cf9833e18b4cbc4a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c7025688ee62512d0) (by decide) (by decide)

theorem c00480e00561e2c3c : Universal (edge c27b34e1e71ad65c4) 18 :=
  LeafCertificates.relabel c27b34e1e71ad65c4 c37e4b8b24a1dd968 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16]).get false (by decide) (by decide) (by exact @ce2c6b9500b55d636) (by decide)

def cc24176604a0ec222 : Rule (edge c98040c22c62515c4) :=
  labelled_rule c98040c22c62515c4 c4038fb9b25c265fd cf9833e18b4cbc4a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c7025688ee62512d0) (by decide) (by decide)

def ceffbef81a22ad66f : Rule (edge ce40c4f22446155c2) :=
  labelled_rule ce40c4f22446155c2 c4038fb9b25c265fd cab93f3641b8e66f5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @cb509291a682b0689) (by decide) (by decide)

theorem c9ebb5667a1eb952c : Universal (edge cbaf39bd88c9d73cd) 19 :=
  LeafCertificates.relabel cbaf39bd88c9d73cd c77c92310b272d000 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17]).get false (by decide) (by decide) (by exact @c80b30104c79e791c) (by decide)

def cbf93a483d63d8906 : Rule (edge c9cfa8349648415cb) :=
  labelled_rule c9cfa8349648415cb c23c160a343dda29e cf9833e18b4cbc4a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c7025688ee62512d0) (by decide) (by decide)

theorem c58afd11ba5791682 : Universal (edge c4407e5197d0b8090) 16 :=
  by_window ([cb01eac4e74e3a222, c49eb89e5f4dba1ad] : List (Rule (edge c4407e5197d0b8090))).get 16 5 0 (by decide) (by decide)

def c1cce7fa710dd29d4 : Rule (edge c9cfa8349648415cb) :=
  labelled_rule c9cfa8349648415cb c333a878e83ea8d96 c46e7c36033359cc1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @cf6753a6e75ad8975) (by decide) (by decide)

theorem ce3395f39660eced5 : Universal (edge c147ff79bb84de2cc) 12 :=
  LeafCertificates.relabel c147ff79bb84de2cc cca9baa984aca59b0 ([0, 1, 4, 5, 6, 7, 8, 9, 10, 2, 3]).get false (by decide) (by decide) (by exact @cbeb6ac195c2a8bec) (by decide)

def c0534f0bdcfa07442 : Rule (edge c5a49dee0bd850750) :=
  labelled_rule c5a49dee0bd850750 c333a878e83ea8d96 cc12be39cdbaeeb36 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cef4bfec08610b4d2) (by decide) (by decide)

def cd6d6cc3887540163 : Rule (edge c3c28d6a26825ec41) :=
  labelled_rule c3c28d6a26825ec41 c506505ea77394bb5 cb1206fdc671ba0ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cecedf474aedb01d9) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

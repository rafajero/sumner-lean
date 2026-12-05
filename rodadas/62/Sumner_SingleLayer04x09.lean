import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_SingleLayer01x00
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x05

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def ce20f3015ec2d3b49 : PortOrder.Rule (edge cea359cfd37482a3b) :=
  PortOrder.labelled cea359cfd37482a3b (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd0fcb41088637ff3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd0fcb41088637ff3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc66a07aa312bb564) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cea359cfd37482a3b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd0fcb41088637ff3 c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c622fcd306ce4fb3d : PortOrder.Rule (edge cea359cfd37482a3b) :=
  PortOrder.labelled cea359cfd37482a3b (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c24e05113e902bf58 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cea359cfd37482a3b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (c24e05113e902bf58 e.1) (c24e05113e902bf58 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3135884a65e135c4 : PortOrder.Rule (edge c673fff120bb3a9f5) :=
  PortOrder.labelled c673fff120bb3a9f5 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c615f8cffd14d4311 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c615f8cffd14d4311 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cfc1de5ac9a98d689) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c673fff120bb3a9f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c615f8cffd14d4311 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c217d594adf11f7e4 : PortOrder.Rule (edge c673fff120bb3a9f5) :=
  PortOrder.labelled c673fff120bb3a9f5 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cb1d24c61c271ce9c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c673fff120bb3a9f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (cb1d24c61c271ce9c e.1) (cb1d24c61c271ce9c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0dabd1ca996f74dd : PortOrder.Rule (edge ceeb38010a9862a73) :=
  PortOrder.labelled ceeb38010a9862a73 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8c271b8b9b511b31 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c8c271b8b9b511b31 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c35a70fc6e90e7e7d) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceeb38010a9862a73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8c271b8b9b511b31 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c16ad1ea8227a21b9 : PortOrder.Rule (edge ceeb38010a9862a73) :=
  PortOrder.labelled ceeb38010a9862a73 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c09d7495d71f71e3d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceeb38010a9862a73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (c09d7495d71f71e3d e.1) (c09d7495d71f71e3d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c626d7adf165f3bec : PortOrder.Rule (edge cf7bd692f27dcc8e8) :=
  PortOrder.labelled cf7bd692f27dcc8e8 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60f16c09d1611d57 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c60f16c09d1611d57 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cfcf5d919b1ba686c) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf7bd692f27dcc8e8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60f16c09d1611d57 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c40163cc4a05f546d : PortOrder.Rule (edge cf7bd692f27dcc8e8) :=
  PortOrder.labelled cf7bd692f27dcc8e8 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c6160ab3860f0905d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf7bd692f27dcc8e8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (c6160ab3860f0905d e.1) (c6160ab3860f0905d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cf37cfec03b7848f4 : Universal (edge cbc84999b387786a0) 17 :=
  LeafCertificates.relabel cbc84999b387786a0 c179ec7498f40ba15 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c2a0b4ad7b78135ad) (by decide)

noncomputable def c331cfb0d0f889569 : PortOrder.Rule (edge c292016168a2c29c8) :=
  PortOrder.labelled c292016168a2c29c8 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c730eec7c4d476bc3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c292016168a2c29c8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (c730eec7c4d476bc3 e.1) (c730eec7c4d476bc3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca0e17da5a2c06a5e : PortOrder.Rule (edge c99ef2d253f6d16cd) :=
  PortOrder.labelled c99ef2d253f6d16cd (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cf3420d9fd247f8b3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c99ef2d253f6d16cd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (cf3420d9fd247f8b3 e.1) (cf3420d9fd247f8b3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9757ff6fb723717b : PortOrder.Rule (edge c27ad5152b96c8df4) :=
  PortOrder.labelled c27ad5152b96c8df4 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c68b88b362e73e075 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c68b88b362e73e075 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf0f7e451842e39e5) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c27ad5152b96c8df4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c68b88b362e73e075 c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc83c868e0d8b1655 : PortOrder.Rule (edge c27ad5152b96c8df4) :=
  PortOrder.labelled c27ad5152b96c8df4 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c27ad5152b96c8df4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1e1449da9a026a88 : PortOrder.Rule (edge ce1232f0c84d7eea3) :=
  PortOrder.labelled ce1232f0c84d7eea3 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c25d17d3b95fead47 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c25d17d3b95fead47 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2dff957ca4e5cc52) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce1232f0c84d7eea3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c25d17d3b95fead47 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1e5ec4489a2e0efe : PortOrder.Rule (edge ce1232f0c84d7eea3) :=
  PortOrder.labelled ce1232f0c84d7eea3 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce1232f0c84d7eea3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2be36ca4f1537591 : PortOrder.Rule (edge ce81fff17a57676bd) :=
  PortOrder.labelled ce81fff17a57676bd (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7c8092fc65fd56bd c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7c8092fc65fd56bd c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6ad33773486868fe) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce81fff17a57676bd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7c8092fc65fd56bd c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8496410f800b7b90 : PortOrder.Rule (edge ce81fff17a57676bd) :=
  PortOrder.labelled ce81fff17a57676bd (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce81fff17a57676bd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf30464765954deff : PortOrder.Rule (edge c51ad7fbe80b3f230) :=
  PortOrder.labelled c51ad7fbe80b3f230 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c18f538208361c24e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c18f538208361c24e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc149bd0a4625091f) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c51ad7fbe80b3f230.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c18f538208361c24e c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb51d1d025d1bd377 : PortOrder.Rule (edge c51ad7fbe80b3f230) :=
  PortOrder.labelled c51ad7fbe80b3f230 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c51ad7fbe80b3f230.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cca970f3604bb39ca : PortOrder.Rule (edge c62bae15cadbba54e) :=
  PortOrder.labelled c62bae15cadbba54e (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c62bae15cadbba54e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c10af51076ad3f01b c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca9af71e3ae159132 : PortOrder.Rule (edge c7ea9ad12948a0992) :=
  PortOrder.labelled c7ea9ad12948a0992 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c67ae016b8362fdfa c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c67ae016b8362fdfa c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ccd713d0b498eb196) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7ea9ad12948a0992.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c67ae016b8362fdfa c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca46da67ac4d8e2d1 : PortOrder.Rule (edge c7ea9ad12948a0992) :=
  PortOrder.labelled c7ea9ad12948a0992 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7ea9ad12948a0992.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c737a233bd1e865e5 : PortOrder.Rule (edge cd769c8d1acd7e770) :=
  PortOrder.labelled cd769c8d1acd7e770 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c63d383d851e78de5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c63d383d851e78de5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca82c3e77fb9eed13) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd769c8d1acd7e770.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c63d383d851e78de5 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd0545d5e2eb7ac45 : PortOrder.Rule (edge cd769c8d1acd7e770) :=
  PortOrder.labelled cd769c8d1acd7e770 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd769c8d1acd7e770.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb67fedda592746ef : PortOrder.Rule (edge cd2d252671ab4d7b4) :=
  PortOrder.labelled cd2d252671ab4d7b4 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c58a31bb3e2a236ad c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c58a31bb3e2a236ad c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6834b2248cfef463) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd2d252671ab4d7b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c58a31bb3e2a236ad c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce3bc36974ab7849c : PortOrder.Rule (edge cd2d252671ab4d7b4) :=
  PortOrder.labelled cd2d252671ab4d7b4 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd2d252671ab4d7b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbcb75887b4a36408 : PortOrder.Rule (edge ca8655fbda6be9180) :=
  PortOrder.labelled ca8655fbda6be9180 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5613b63824f1a455 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5613b63824f1a455 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c883ebbff2f93e498) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8655fbda6be9180.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5613b63824f1a455 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c200adecfdf03139a : PortOrder.Rule (edge ca8655fbda6be9180) :=
  PortOrder.labelled ca8655fbda6be9180 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c10af51076ad3f01b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8655fbda6be9180.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c10af51076ad3f01b c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ccf4d0f58770c317f : Rule (edge cbbeb02c5b8ccac1c) :=
  labelled_rule cbbeb02c5b8ccac1c ccb217ba30662b970 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @caf6699550808451f) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c12cb23d1b3d3cec8 : PortOrder.Rule (edge c1a48fe4be049ce87) :=
  PortOrder.labelled c1a48fe4be049ce87 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1a48fe4be049ce87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7fb7e15f177dd402 : PortOrder.Rule (edge c95d23abb66a733fe) :=
  PortOrder.labelled c95d23abb66a733fe (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c85f9d5e004d18110 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c95d23abb66a733fe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c85f9d5e004d18110 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6606edd11ba193ca : PortOrder.Rule (edge c7af7f03ec116515c) :=
  PortOrder.labelled c7af7f03ec116515c (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c85f9d5e004d18110 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7af7f03ec116515c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c85f9d5e004d18110 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c22ebac6de3bbc54c : PortOrder.Rule (edge c8481a554cc676213) :=
  PortOrder.labelled c8481a554cc676213 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c85f9d5e004d18110 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8481a554cc676213.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c85f9d5e004d18110 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca8ec40ca5a9053eb : PortOrder.Rule (edge c00991c17944c1944) :=
  PortOrder.labelled c00991c17944c1944 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c85f9d5e004d18110 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c00991c17944c1944.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c85f9d5e004d18110 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c5f0eed5e9496e62a : Rule (edge c7ced9bfd099de8ee) :=
  labelled_rule c7ced9bfd099de8ee cbc38179e25402d06 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cbb4a20865b777754) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c183c2d413ad19897 : Rule (edge c7ced9bfd099de8ee) :=
  labelled_rule c7ced9bfd099de8ee c333a878e83ea8d96 ce2656a20148c8082 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @cc9254940b3c57bc7) (by decide) (by decide)

def cf27f82cb4190fba6 : Rule (edge c088f474d997f596e) :=
  labelled_rule c088f474d997f596e c4038fb9b25c265fd ce2656a20148c8082 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @cc9254940b3c57bc7) (by decide) (by decide)

def c2dba5fbbc9760264 : Rule (edge ce6afeaf96da2deb3) :=
  labelled_rule ce6afeaf96da2deb3 c23c160a343dda29e ce2656a20148c8082 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @cc9254940b3c57bc7) (by decide) (by decide)

def c1f3b28eacec28a48 : Rule (edge c5c58f4eca1e595b4) :=
  labelled_rule c5c58f4eca1e595b4 c610b7f39ce6e06a1 ce2656a20148c8082 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5]).get
    6 14 (by exact @c3ce7e2d578d5b7e1) (by exact @cc9254940b3c57bc7) (by decide) (by decide)

theorem c621c350067b1f098 : Universal (edge c7d4f3d7b30a804de) 17 :=
  combine_pieces c7d4f3d7b30a804de caa9b670edd814cb1 c297a483088eba1b4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @c834a1ebfbea65086) (by exact @cfcff11f5d3cbd714) (by decide) (by decide)

theorem c92493bdd5e9fa777 : Universal (edge cd52239e3e762d89a) 14 :=
  combine_pieces cd52239e3e762d89a ce2656a20148c8082 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    14 1 (by exact @cc9254940b3c57bc7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c05fafceea86cbecb : Universal (edge c8a7d1bf74cb6ca8a) 18 :=
  combine_pieces c8a7d1bf74cb6ca8a ca282e1e1c9e3dbd2 c85f9d5e004d18110 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    9 12 (by exact @cc5ecbedd8b054a9b) (by exact @cd35401d1b9415825) (by decide) (by decide)

def c80c56484af9df8e8 : Rule (edge c960e560614157338) :=
  labelled_rule c960e560614157338 c4038fb9b25c265fd cfb8cd8b730415421 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cac55b4847c7c6cd1) (by decide) (by decide)

def cae0c75a3f9d09c85 : Rule (edge c960e560614157338) :=
  labelled_rule c960e560614157338 c506505ea77394bb5 cdcfa815dbd197dde ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c78f9026e93843909) (by decide) (by decide)

theorem caa1adbaa05639fb0 : Universal (edge cf0ead15a6b06bf20) 19 :=
  combine_pieces cf0ead15a6b06bf20 c7ee418bb889beef0 c85f9d5e004d18110 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @cb03968306f208b9c) (by exact @cd35401d1b9415825) (by decide) (by decide)

noncomputable def cf84677f52262f34b : PortOrder.Rule (edge c6889137cb2ac0a9e) :=
  PortOrder.labelled c6889137cb2ac0a9e (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6889137cb2ac0a9e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7ae6d47f12723e1a : PortOrder.Rule (edge c6889137cb2ac0a9e) :=
  PortOrder.labelled c6889137cb2ac0a9e (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6889137cb2ac0a9e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c85f9d5e004d18110 c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c1425aecd6a0777a4 : Rule (edge cfca8498dfd23eff6) :=
  labelled_rule cfca8498dfd23eff6 cd92cfbf3d07b107d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cb569db07526f39bb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c11b1accb538c90c3 : Rule (edge c0c051f43ec7f2cb0) :=
  labelled_rule c0c051f43ec7f2cb0 c6526bb5d1a420745 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c79f0d930a2f2ebd6) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c7f274e0c5c13d0f1 : PortOrder.Rule (edge cc8036c6907187f91) :=
  PortOrder.labelled cc8036c6907187f91 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc8036c6907187f91.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c905b0e682675a8ef : PortOrder.Rule (edge c5fd32b73282f0ab4) :=
  PortOrder.labelled c5fd32b73282f0ab4 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5fd32b73282f0ab4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf684f4b840ed0c78 : PortOrder.Rule (edge c342b600deb1975ba) :=
  PortOrder.labelled c342b600deb1975ba (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c342b600deb1975ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ca2bbff8442a03cdf c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced0636f93caf45ab : PortOrder.Rule (edge c42d640bd8b40706b) :=
  PortOrder.labelled c42d640bd8b40706b (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c42d640bd8b40706b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e ca2bbff8442a03cdf c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c605b5541e5ddfc07 : PortOrder.Rule (edge ce4c50454ca4ca2a7) :=
  PortOrder.labelled ce4c50454ca4ca2a7 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce4c50454ca4ca2a7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf607e23225940a96 : PortOrder.Rule (edge c212e3827ff432f3f) :=
  PortOrder.labelled c212e3827ff432f3f (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c212e3827ff432f3f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9d8ebf21cd631135 : PortOrder.Rule (edge c6851d570041d049e) :=
  PortOrder.labelled c6851d570041d049e (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6851d570041d049e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb ca2bbff8442a03cdf c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9b6bb0f8389af813 : PortOrder.Rule (edge c43f0ace5cc163fdf) :=
  PortOrder.labelled c43f0ace5cc163fdf (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c43f0ace5cc163fdf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e ca2bbff8442a03cdf c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc194e0fd2a6a8ee3 : PortOrder.Rule (edge c6a1b9a36ef085ae1) :=
  PortOrder.labelled c6a1b9a36ef085ae1 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb1884a8b8796f166 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    c9f4a8c681bcfc57a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a1b9a36ef085ae1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb1884a8b8796f166 c506505ea77394bb5) p)) (c9f4a8c681bcfc57a e.1) (c9f4a8c681bcfc57a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9726c442905533f2 : PortOrder.Rule (edge c6a1b9a36ef085ae1) :=
  PortOrder.labelled c6a1b9a36ef085ae1 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c0d5b11d6eaa1e993 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a1b9a36ef085ae1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c0d5b11d6eaa1e993 e.1) (c0d5b11d6eaa1e993 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccf0675455fa8b1c8 : PortOrder.Rule (edge cdba959febdba7b40) :=
  PortOrder.labelled cdba959febdba7b40 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c349ebe0a336ff74e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c349ebe0a336ff74e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce6319cfd750f3264) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdba959febdba7b40.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c349ebe0a336ff74e c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd812e9bd0a410190 : PortOrder.Rule (edge cdba959febdba7b40) :=
  PortOrder.labelled cdba959febdba7b40 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c24e05113e902bf58 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdba959febdba7b40.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c24e05113e902bf58 e.1) (c24e05113e902bf58 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbe88d1f5b9fd7ccc : PortOrder.Rule (edge c2dcad6a12c403055) :=
  PortOrder.labelled c2dcad6a12c403055 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2e5b13fb9327fdb5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2e5b13fb9327fdb5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6bfe2edac898a508) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2dcad6a12c403055.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2e5b13fb9327fdb5 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c147ef9f8d0af0ed8 : PortOrder.Rule (edge c2dcad6a12c403055) :=
  PortOrder.labelled c2dcad6a12c403055 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cb1d24c61c271ce9c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2dcad6a12c403055.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cb1d24c61c271ce9c e.1) (cb1d24c61c271ce9c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3d29124c00b33b7a : PortOrder.Rule (edge c368ec299e53aa12f) :=
  PortOrder.labelled c368ec299e53aa12f (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c497fea7509cee4ff c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c497fea7509cee4ff c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c95b745a1b20be580) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c368ec299e53aa12f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c497fea7509cee4ff c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd0bf779d1ca8fdfb : PortOrder.Rule (edge c368ec299e53aa12f) :=
  PortOrder.labelled c368ec299e53aa12f (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c09d7495d71f71e3d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c368ec299e53aa12f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c09d7495d71f71e3d e.1) (c09d7495d71f71e3d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbd4dc1eac826947a : PortOrder.Rule (edge c015fd325d38eaf6b) :=
  PortOrder.labelled c015fd325d38eaf6b (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9b63a57f3f0c70b2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9b63a57f3f0c70b2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6e26dfce89c83e29) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c015fd325d38eaf6b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9b63a57f3f0c70b2 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8ee1612f92a2e210 : PortOrder.Rule (edge c015fd325d38eaf6b) :=
  PortOrder.labelled c015fd325d38eaf6b (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c6160ab3860f0905d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c015fd325d38eaf6b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c6160ab3860f0905d e.1) (c6160ab3860f0905d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc779f946b7720748 : PortOrder.Rule (edge c71f2298d0fbe79b2) :=
  PortOrder.labelled c71f2298d0fbe79b2 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c730eec7c4d476bc3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c71f2298d0fbe79b2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c730eec7c4d476bc3 e.1) (c730eec7c4d476bc3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8ee97df45ea2eb51 : PortOrder.Rule (edge c8da2e599f51dd7ce) :=
  PortOrder.labelled c8da2e599f51dd7ce (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cf3420d9fd247f8b3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8da2e599f51dd7ce.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cf3420d9fd247f8b3 e.1) (cf3420d9fd247f8b3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfe75300c301b9470 : PortOrder.Rule (edge cbbd100ca5a0cf24f) :=
  PortOrder.labelled cbbd100ca5a0cf24f (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdf98263e0f8de330 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cdf98263e0f8de330 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca1ba7386ee95a2b2) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbbd100ca5a0cf24f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdf98263e0f8de330 c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c765410c657da8f0a : PortOrder.Rule (edge cbbd100ca5a0cf24f) :=
  PortOrder.labelled cbbd100ca5a0cf24f (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbbd100ca5a0cf24f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf08e547ba39d2fa9 : PortOrder.Rule (edge cd867560336ad5946) :=
  PortOrder.labelled cd867560336ad5946 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c39621f2ed5db9c21 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c39621f2ed5db9c21 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c60e198e3a2af4c4b) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd867560336ad5946.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c39621f2ed5db9c21 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c478aba2f01d430d7 : PortOrder.Rule (edge cd867560336ad5946) :=
  PortOrder.labelled cd867560336ad5946 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd867560336ad5946.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb0084191f9090c16 : PortOrder.Rule (edge c8d5c6ffd1e9e23cf) :=
  PortOrder.labelled c8d5c6ffd1e9e23cf (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf94927138d0ab6f7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cf94927138d0ab6f7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c988a820b28370c0b) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8d5c6ffd1e9e23cf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf94927138d0ab6f7 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccc97ee05c2608de5 : PortOrder.Rule (edge c8d5c6ffd1e9e23cf) :=
  PortOrder.labelled c8d5c6ffd1e9e23cf (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8d5c6ffd1e9e23cf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c16d6903d5a0b5899 : PortOrder.Rule (edge ce416d0b553d2cb2d) :=
  PortOrder.labelled ce416d0b553d2cb2d (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c88ccfe635dff1ff0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c88ccfe635dff1ff0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c1369335160cb032c) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce416d0b553d2cb2d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c88ccfe635dff1ff0 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb3f8d346f3eacfa : PortOrder.Rule (edge ce416d0b553d2cb2d) :=
  PortOrder.labelled ce416d0b553d2cb2d (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce416d0b553d2cb2d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb87cc9c8df003f5 : PortOrder.Rule (edge cb34c21d190dfeaa5) :=
  PortOrder.labelled cb34c21d190dfeaa5 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb34c21d190dfeaa5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf3ab5486b250effe : PortOrder.Rule (edge c948d408f09d69457) :=
  PortOrder.labelled c948d408f09d69457 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c826086b7b7b879b9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c826086b7b7b879b9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c627084acbfd08499) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c948d408f09d69457.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c826086b7b7b879b9 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5c52c664952fd137 : PortOrder.Rule (edge c948d408f09d69457) :=
  PortOrder.labelled c948d408f09d69457 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c948d408f09d69457.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c518ac97414e970fe : PortOrder.Rule (edge c3a03b6f6a4ddfb6a) :=
  PortOrder.labelled c3a03b6f6a4ddfb6a (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce7a7660ed55d0ca6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce7a7660ed55d0ca6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c4d8a386316ec7299) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3a03b6f6a4ddfb6a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce7a7660ed55d0ca6 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9f8f6e2b099a61aa : PortOrder.Rule (edge c3a03b6f6a4ddfb6a) :=
  PortOrder.labelled c3a03b6f6a4ddfb6a (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3a03b6f6a4ddfb6a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4001b767a6c8667e : PortOrder.Rule (edge c3afe4ba6184f970c) :=
  PortOrder.labelled c3afe4ba6184f970c (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbef47f4c67602fa0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbef47f4c67602fa0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb93bf17e07beb9b4) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3afe4ba6184f970c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbef47f4c67602fa0 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5ae6102f3439d268 : PortOrder.Rule (edge c3afe4ba6184f970c) :=
  PortOrder.labelled c3afe4ba6184f970c (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3afe4ba6184f970c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc ca2bbff8442a03cdf c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6a70c84bc4ef6934 : PortOrder.Rule (edge ce8384bc302da5a79) :=
  PortOrder.labelled ce8384bc302da5a79 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 caee495d410028190 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 caee495d410028190 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c62541be5fedb1ed8) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8384bc302da5a79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 caee495d410028190 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c58d23fb290d67077 : PortOrder.Rule (edge ce8384bc302da5a79) :=
  PortOrder.labelled ce8384bc302da5a79 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 ca2bbff8442a03cdf c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 ca2bbff8442a03cdf c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @ce8d64bb9482d2a5b) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8384bc302da5a79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 ca2bbff8442a03cdf c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ce24dc02e488239f0 : Rule (edge cb4376c14f28d4ac9) :=
  labelled_rule cb4376c14f28d4ac9 c040fdedee3031a9c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c5eb72585cb5cb403) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c96cb34226a67a79b : PortOrder.Rule (edge c61ae6629c09b00d6) :=
  PortOrder.labelled c61ae6629c09b00d6 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c61ae6629c09b00d6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce6f598973363b3a9 : PortOrder.Rule (edge ca44bb3fcce5e5ba2) :=
  PortOrder.labelled ca44bb3fcce5e5ba2 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cb1884a8b8796f166 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca44bb3fcce5e5ba2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb1884a8b8796f166 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce5812f4ae5ce4147 : PortOrder.Rule (edge c8ef3a1cf5abedb0d) :=
  PortOrder.labelled c8ef3a1cf5abedb0d (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cb1884a8b8796f166 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8ef3a1cf5abedb0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cb1884a8b8796f166 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c20c3151ba593b19e : PortOrder.Rule (edge c1b3b8d20b8ded873) :=
  PortOrder.labelled c1b3b8d20b8ded873 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cb1884a8b8796f166 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1b3b8d20b8ded873.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cb1884a8b8796f166 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c819465d2b512a0a4 : PortOrder.Rule (edge ca1d4869f5545b1b5) :=
  PortOrder.labelled ca1d4869f5545b1b5 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cb1884a8b8796f166 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca1d4869f5545b1b5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cb1884a8b8796f166 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cb6f2daedb806672d : Rule (edge c519182e707a470ef) :=
  labelled_rule c519182e707a470ef c1be1ed217e57d861 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c4e5785bc834fa254) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0c721b2a3b0c9358 : Rule (edge c519182e707a470ef) :=
  labelled_rule c519182e707a470ef c333a878e83ea8d96 c2db9dc466ab704c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c9318bd7c00bb9b37) (by decide) (by decide)

def cc342f38c36f3aa58 : Rule (edge c9207c3adb975132f) :=
  labelled_rule c9207c3adb975132f c4038fb9b25c265fd c2db9dc466ab704c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c9318bd7c00bb9b37) (by decide) (by decide)

def c6a4bab0d20a5f097 : Rule (edge c817bbf84776d93af) :=
  labelled_rule c817bbf84776d93af c23c160a343dda29e c2db9dc466ab704c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c9318bd7c00bb9b37) (by decide) (by decide)

def cf584125f6de64198 : Rule (edge ccf714b9300b78dbc) :=
  labelled_rule ccf714b9300b78dbc c610b7f39ce6e06a1 c2db9dc466ab704c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c9318bd7c00bb9b37) (by decide) (by decide)

theorem c7025688ee62512d0 : Universal (edge cf9833e18b4cbc4a7) 12 :=
  combine_pieces cf9833e18b4cbc4a7 c2db9dc466ab704c7 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @c9318bd7c00bb9b37) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cb509291a682b0689 : Universal (edge cab93f3641b8e66f5) 10 :=
  combine_pieces cab93f3641b8e66f5 c0020eff9af64ad37 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    10 1 (by exact @c7cfbafdc8c3f801a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c1d3ac77b973ec1ed : Rule (edge ce40c4f22446155c2) :=
  labelled_rule ce40c4f22446155c2 c1fbf6d32ad0cb882 cdcfa815dbd197dde ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cb9ea8b28f7e03af2) (by exact @c78f9026e93843909) (by decide) (by decide)

def c49eb89e5f4dba1ad : Rule (edge c4407e5197d0b8090) :=
  labelled_rule c4407e5197d0b8090 cb83af5eb2acc8c3d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c0a1347a873d876ac) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c183535a100941ded : Rule (edge c40165edaf0d0cdf8) :=
  labelled_rule c40165edaf0d0cdf8 c1fbf6d32ad0cb882 cf69b0f820ea9885f ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @cb9ea8b28f7e03af2) (by exact @cbf048e329767f28e) (by decide) (by decide)

theorem cef4bfec08610b4d2 : Universal (edge cc12be39cdbaeeb36) 10 :=
  combine_pieces cc12be39cdbaeeb36 c0020eff9af64ad37 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @c7cfbafdc8c3f801a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c87125602078c43d1 : Rule (edge ce2d3d02f9aef6bf5) :=
  labelled_rule ce2d3d02f9aef6bf5 c333a878e83ea8d96 c8a486646a9f179b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c6977c4d22b7d3ad5) (by decide) (by decide)

def cd34451a9680aebe2 : Rule (edge c35deec2a769a83ff) :=
  labelled_rule c35deec2a769a83ff c318e866e782d32cc c8a486646a9f179b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @c6977c4d22b7d3ad5) (by decide) (by decide)

def c115ff58ecc976d32 : Rule (edge cc85ec39431230950) :=
  labelled_rule cc85ec39431230950 c4781a4657d72e7b6 c8a486646a9f179b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @cd06fbaed28e3fe49) (by exact @c6977c4d22b7d3ad5) (by decide) (by decide)

theorem cecedf474aedb01d9 : Universal (edge cb1206fdc671ba0ae) 12 :=
  LeafCertificates.relabel cb1206fdc671ba0ae cd6549060a0192647 ([0, 5, 1, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @ca31f54ecd36a256c) (by decide)

noncomputable def c08028e680191116f : PortOrder.Rule (edge c520d6df30723fc3e) :=
  PortOrder.labelled c520d6df30723fc3e (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c520d6df30723fc3e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf9550932a3f8b0c7 : PortOrder.Rule (edge c520d6df30723fc3e) :=
  PortOrder.labelled c520d6df30723fc3e (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cfd0f43f3f459d5d9) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c520d6df30723fc3e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb1884a8b8796f166 c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

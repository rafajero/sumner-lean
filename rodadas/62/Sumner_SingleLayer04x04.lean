import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def c337fabe546576966 : PortOrder.Rule (edge cad1cd24c4eaf19d3) :=
  PortOrder.labelled cad1cd24c4eaf19d3 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cdf98263e0f8de330 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cdf98263e0f8de330 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca1ba7386ee95a2b2) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad1cd24c4eaf19d3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cdf98263e0f8de330 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cae9c4c35d60d09af : PortOrder.Rule (edge cad1cd24c4eaf19d3) :=
  PortOrder.labelled cad1cd24c4eaf19d3 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad1cd24c4eaf19d3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd289a24da7ba5d5f : PortOrder.Rule (edge cad1cd24c4eaf19d3) :=
  PortOrder.labelled cad1cd24c4eaf19d3 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad1cd24c4eaf19d3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5cf189e5216264f2 : PortOrder.Rule (edge cff5b110e03b4307d) :=
  PortOrder.labelled cff5b110e03b4307d (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c39621f2ed5db9c21 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c39621f2ed5db9c21 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c60e198e3a2af4c4b) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cff5b110e03b4307d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c39621f2ed5db9c21 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb669e755df5c35bf : PortOrder.Rule (edge cff5b110e03b4307d) :=
  PortOrder.labelled cff5b110e03b4307d (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cff5b110e03b4307d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2a62ef4771cb959a : PortOrder.Rule (edge cff5b110e03b4307d) :=
  PortOrder.labelled cff5b110e03b4307d (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cff5b110e03b4307d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccc6c8690541acf36 : PortOrder.Rule (edge c06316959e3183c12) :=
  PortOrder.labelled c06316959e3183c12 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cf94927138d0ab6f7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cf94927138d0ab6f7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c988a820b28370c0b) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c06316959e3183c12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cf94927138d0ab6f7 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce7f703ce05efc015 : PortOrder.Rule (edge c06316959e3183c12) :=
  PortOrder.labelled c06316959e3183c12 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c06316959e3183c12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd46aa19be1328ad5 : PortOrder.Rule (edge c06316959e3183c12) :=
  PortOrder.labelled c06316959e3183c12 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c06316959e3183c12.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca79e93f10e697561 : PortOrder.Rule (edge ca797f91f5dde8873) :=
  PortOrder.labelled ca797f91f5dde8873 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c88ccfe635dff1ff0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c88ccfe635dff1ff0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c1369335160cb032c) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca797f91f5dde8873.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c88ccfe635dff1ff0 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc5f9c2db88cc7087 : PortOrder.Rule (edge ca797f91f5dde8873) :=
  PortOrder.labelled ca797f91f5dde8873 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca797f91f5dde8873.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c77361e6534293121 : PortOrder.Rule (edge ca797f91f5dde8873) :=
  PortOrder.labelled ca797f91f5dde8873 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca797f91f5dde8873.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2b60eb1920776527 : PortOrder.Rule (edge ca8b370caa6ac1dab) :=
  PortOrder.labelled ca8b370caa6ac1dab (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8b370caa6ac1dab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c36c67707d93ec1e2 : PortOrder.Rule (edge ca8b370caa6ac1dab) :=
  PortOrder.labelled ca8b370caa6ac1dab (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8b370caa6ac1dab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4aeeb285c581d8cc : PortOrder.Rule (edge c3dd1efff5fad3f70) :=
  PortOrder.labelled c3dd1efff5fad3f70 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c826086b7b7b879b9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c826086b7b7b879b9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c627084acbfd08499) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3dd1efff5fad3f70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c826086b7b7b879b9 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdcfc9d0dbd35fabb : PortOrder.Rule (edge c3dd1efff5fad3f70) :=
  PortOrder.labelled c3dd1efff5fad3f70 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3dd1efff5fad3f70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdf6feffad24ab46c : PortOrder.Rule (edge c3dd1efff5fad3f70) :=
  PortOrder.labelled c3dd1efff5fad3f70 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3dd1efff5fad3f70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca31261a8dfe315ac : PortOrder.Rule (edge c078f738f6419887d) :=
  PortOrder.labelled c078f738f6419887d (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce7a7660ed55d0ca6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ce7a7660ed55d0ca6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c4d8a386316ec7299) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c078f738f6419887d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce7a7660ed55d0ca6 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8a168b710de7844e : PortOrder.Rule (edge c078f738f6419887d) :=
  PortOrder.labelled c078f738f6419887d (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c078f738f6419887d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf3b4cd10fb3ad4a1 : PortOrder.Rule (edge c078f738f6419887d) :=
  PortOrder.labelled c078f738f6419887d (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c078f738f6419887d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb37e533095488b42 : PortOrder.Rule (edge c413183df2eea36e7) :=
  PortOrder.labelled c413183df2eea36e7 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cbef47f4c67602fa0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cbef47f4c67602fa0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cb93bf17e07beb9b4) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c413183df2eea36e7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cbef47f4c67602fa0 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7c4e78c9abd64969 : PortOrder.Rule (edge c413183df2eea36e7) :=
  PortOrder.labelled c413183df2eea36e7 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c413183df2eea36e7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c03419b225170090c : PortOrder.Rule (edge c413183df2eea36e7) :=
  PortOrder.labelled c413183df2eea36e7 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c413183df2eea36e7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc385266ad15bd6e6 : PortOrder.Rule (edge c6157d365fe93c040) :=
  PortOrder.labelled c6157d365fe93c040 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 caee495d410028190 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 caee495d410028190 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c62541be5fedb1ed8) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6157d365fe93c040.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 caee495d410028190 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c89c1f80eed8adb8f : PortOrder.Rule (edge c6157d365fe93c040) :=
  PortOrder.labelled c6157d365fe93c040 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6157d365fe93c040.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfd0bb0f0d6ff6a96 : PortOrder.Rule (edge c6157d365fe93c040) :=
  PortOrder.labelled c6157d365fe93c040 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6157d365fe93c040.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c15fd495bc1eab79a : Universal (edge cdb3800160aabe5bc) 14 :=
  by_window ([c5b517ad3c86c2ec5, c9816595a79116329] : List (Rule (edge cdb3800160aabe5bc))).get 14 0 7 (by decide) (by decide)

def ce3131cb8bd372fac : Rule (edge c780821467a23ba85) :=
  labelled_rule c780821467a23ba85 c2a4b23abfd932f19 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @ce97ed6a9955f733d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ceaefd9166915c2ca : Rule (edge c26b191bd8c4535d9) :=
  labelled_rule c26b191bd8c4535d9 c00b13750dafa08a2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cd535de38bdc871fe) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c000bc2a98ce14a99 : PortOrder.Rule (edge c54df25469ef83610) :=
  PortOrder.labelled c54df25469ef83610 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c54df25469ef83610.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf1b0af8ba7bc3560 : PortOrder.Rule (edge c597e657dea76ce78) :=
  PortOrder.labelled c597e657dea76ce78 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c597e657dea76ce78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce97f212ecca22acf : PortOrder.Rule (edge ce14d154347264dba) :=
  PortOrder.labelled ce14d154347264dba (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce14d154347264dba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c92de62ddd425248b c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c540c1d3bc3c4be7b : PortOrder.Rule (edge c906f874c34468876) :=
  PortOrder.labelled c906f874c34468876 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c906f874c34468876.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c92de62ddd425248b c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c52bc2d72ca51e634 : PortOrder.Rule (edge c0691ba392f0f52ee) :=
  PortOrder.labelled c0691ba392f0f52ee (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0691ba392f0f52ee.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c92de62ddd425248b c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca32e211b483cacf2 : PortOrder.Rule (edge c8d40f128c2634b5f) :=
  PortOrder.labelled c8d40f128c2634b5f (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8d40f128c2634b5f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c92de62ddd425248b c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1389a9badcfe7a5a : PortOrder.Rule (edge c386dd3f2117760cf) :=
  PortOrder.labelled c386dd3f2117760cf (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c386dd3f2117760cf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c92de62ddd425248b c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c806cf4f47a2a0333 : PortOrder.Rule (edge c47871a5155fa272c) :=
  PortOrder.labelled c47871a5155fa272c (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c92de62ddd425248b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c47871a5155fa272c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c92de62ddd425248b c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c1f36e2043164d859 : Rule (edge c59d2306a7aac9b25) :=
  labelled_rule c59d2306a7aac9b25 cbf8dce5acac8e965 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cf6e81ce35dc6d59a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c718097052ba112bc : Universal (edge cca4e684fb4e28d90) 16 :=
  ScoreSeed.by_scores ([c7448bd1c2e1f08ec, ce397396680a1035f] : List (Rule (edge cca4e684fb4e28d90))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge cca4e684fb4e28d90) (E:=edge ca9cf8610616dfd2f) (by decide) c41ba736093d5c226 (by decide))

def c472771c5f1f6b0d4 : Rule (edge c59d2306a7aac9b25) :=
  labelled_rule c59d2306a7aac9b25 c6908af8c87dfe9b6 ce2656a20148c8082 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @cc9254940b3c57bc7) (by decide) (by decide)

theorem c2c1968db13bb61f8 : Universal (edge c3e6adb91081cfa3f) 17 :=
  combine_pieces c3e6adb91081cfa3f c7f26bb9220e70106 c92de62ddd425248b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c6b60499cf53b6755) (by decide) (by decide)

theorem c69a913024e673bc6 : Universal (edge c571949966d6ddecf) 18 :=
  combine_pieces c571949966d6ddecf c7517c4eb6b9365ab c92de62ddd425248b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c6b60499cf53b6755) (by decide) (by decide)

theorem cf56da84af0a70ee0 : Universal (edge c985b4eabf68db611) 14 :=
  combine_pieces c985b4eabf68db611 cfa122af219690bfc c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @cf90edb6c78a2e02f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c172820bc2a483840 : Universal (edge c8184663535f1e7f7) 16 :=
  by_window ([c6a532e0d4ea09132] : List (Rule (edge c8184663535f1e7f7))).get 16 0 8 (by decide) (by decide)

theorem ce3e2bb70971bc168 : Universal (edge c995229251a99b87d) 19 :=
  combine_pieces c995229251a99b87d c69d8d0d152c89ee5 c92de62ddd425248b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @cc9f72d394a53c4be) (by exact @c6b60499cf53b6755) (by decide) (by decide)

theorem c646d0dee6b0c24ef : Universal (edge ca175c3344e1eda52) 20 :=
  combine_pieces ca175c3344e1eda52 c996d5186ea5eed9c cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c8ce0f14fe5304bbf) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c9b2685d2e797ce6c : Universal (edge c694bc314cf78b413) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c694bc314cf78b413))).get ([c18964c20231b0e3b] : List (PortOrder.Rule (edge c694bc314cf78b413))).get 38 19 (by decide) (by decide) (by decide)

noncomputable def c25b1a8a163e7f5a1 : PortOrder.Rule (edge cd4b962b6f06595e2) :=
  PortOrder.labelled cd4b962b6f06595e2 (PortOrder.four 0 2 17 0) (PortOrder.four 0 2 19 0) (PortOrder.four 0 19 19 0)
    (PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c179338dac11878df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cf6e31052a120d75e c179338dac11878df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7a9b827b73cf5980) (by exact @c4d80ca1b56f27e69) (by exact @c7227043c9b76d235))
    cb7e2f88170aba37a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd4b962b6f06595e2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c179338dac11878df c506505ea77394bb5) p)) (cb7e2f88170aba37a e.1) (cb7e2f88170aba37a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c247cf2dd1ce870df : Universal (edge cc446cb02c3f9e5e3) 17 :=
  combine_pieces cc446cb02c3f9e5e3 caa9b670edd814cb1 c68b88b362e73e075 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @c834a1ebfbea65086) (by exact @cf0f7e451842e39e5) (by decide) (by decide)

def c91a87dd437727de7 : Rule (edge cf51f025251fadd03) :=
  labelled_rule cf51f025251fadd03 c5b2bc6372331b1a8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c90b39cc0030f6ee6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0a1cc63bd1360ae5 : Universal (edge c3e141f9a48806c9f) 16 :=
  by_window ([c512fb770c07ad95d, c813ca2b1f067ac66] : List (Rule (edge c3e141f9a48806c9f))).get 16 0 8 (by decide) (by decide)

theorem c0a69e41c66a4b563 : Universal (edge c8eb2d2350ab95e5e) 14 :=
  ScoreSeed.by_scores ([cce42a2f5c365c50b, cfeb0befccbd8adc6, c49dbb6a3ac1e98c0] : List (Rule (edge c8eb2d2350ab95e5e))).get 14 5 7 (by decide) (PortOrder.turn_middle (D:=edge c8eb2d2350ab95e5e) (E:=edge cb9c9c76bf81e81e0) (by decide) c55c86de47e8ac674 (by decide))

def ca5c72be2e16b2659 : Rule (edge c7e9e9dd0d287ec27) :=
  labelled_rule c7e9e9dd0d287ec27 c68b88b362e73e075 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @cf0f7e451842e39e5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1b7354a028abd7a6 : Universal (edge c2356149a814602a0) 18 :=
  combine_pieces c2356149a814602a0 ca282e1e1c9e3dbd2 c92de62ddd425248b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 12 (by exact @cc5ecbedd8b054a9b) (by exact @c6b60499cf53b6755) (by decide) (by decide)

theorem c0a79472a0d328647 : Universal (edge c27e04915d62d7b6f) 17 :=
  by_window ([c7feba82299deaf9a, cfe4a208ae1737c39] : List (Rule (edge c27e04915d62d7b6f))).get 17 0 8 (by decide) (by decide)

theorem cea485f193eadca7c : Universal (edge c55fb23a568796ae8) 16 :=
  by_window ([ce8f1d96279c9854d, c90768723a4fddfa0] : List (Rule (edge c55fb23a568796ae8))).get 16 0 8 (by decide) (by decide)

theorem c1af389c09d8cc916 : Universal (edge c197c0b23bf7dac68) 19 :=
  combine_pieces c197c0b23bf7dac68 c7ee418bb889beef0 c92de62ddd425248b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @cb03968306f208b9c) (by exact @c6b60499cf53b6755) (by decide) (by decide)

def ca25bce24e9f2714a : Rule (edge cb0f061ef26490b32) :=
  labelled_rule cb0f061ef26490b32 cc4e4db32a9fbc529 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c8c9fefd09114fdf8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2f0f400c41c1656e : Universal (edge c285d10e66bf573d0) 19 :=
  by_window ([c1b8f5bcdd6cd20fa, cbc6a8bbc92fa0589, c2341bd8dd1a5c0c1] : List (Rule (edge c285d10e66bf573d0))).get 19 0 8 (by decide) (by decide)

theorem ca452fc8498a6b59d : Universal (edge c70043e2fc489ef72) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c70043e2fc489ef72))).get ([ce459c7596f8d3d77] : List (PortOrder.Rule (edge c70043e2fc489ef72))).get 38 19 (by decide) (by decide) (by decide)

def ca199386c1a388b9c : Rule (edge c5806b6cdb00745f1) :=
  labelled_rule c5806b6cdb00745f1 c333a878e83ea8d96 cfce9992cb9127b7d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @ca6068061f7ffca37) (by decide) (by decide)

theorem c661bd558b1f9d1f6 : Universal (edge c350a1c06a9d2a5de) 16 :=
  by_window ([c88f791087d0b1781, cb43dbf5604f999ba] : List (Rule (edge c350a1c06a9d2a5de))).get 16 0 8 (by decide) (by decide)

noncomputable def c310dc85a91689a31 : PortOrder.Rule (edge c3c33d65895f5698c) :=
  PortOrder.labelled c3c33d65895f5698c (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c33d65895f5698c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6db3b6e8960ae0fa : PortOrder.Rule (edge c3c33d65895f5698c) :=
  PortOrder.labelled c3c33d65895f5698c (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c33d65895f5698c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c70bf5068555a84d2 : Universal (edge cee0840feb33d6320) 20 :=
  by_window ([cafcf9fb524c465e6, cbccb34ef8adfb85c] : List (Rule (edge cee0840feb33d6320))).get 20 0 10 (by decide) (by decide)

noncomputable def cc32015879bfc3b49 : PortOrder.Rule (edge c2645e69964958611) :=
  PortOrder.labelled c2645e69964958611 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2645e69964958611.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cadd5df025c0f51be : PortOrder.Rule (edge c2645e69964958611) :=
  PortOrder.labelled c2645e69964958611 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2645e69964958611.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c92de62ddd425248b c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c06a32dedc87f2fa4 : Universal (edge cabf56b23bce27e6f) 15 :=
  LeafCertificates.relabel cabf56b23bce27e6f c362ab4eced231021 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c96b69cde6ba01b76) (by decide)

noncomputable def c66fc779b7fb9f18f : PortOrder.Rule (edge c2b150765592879c9) :=
  PortOrder.labelled c2b150765592879c9 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2b150765592879c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cad983d62d5c9f79e : PortOrder.Rule (edge c2b150765592879c9) :=
  PortOrder.labelled c2b150765592879c9 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c6b60499cf53b6755) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2b150765592879c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c92de62ddd425248b c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c5e381e0afc090c8a : Rule (edge c8cdac47cc4e5eb49) :=
  labelled_rule c8cdac47cc4e5eb49 c506505ea77394bb5 c9f3b6584f5018e94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @ca2a746d3ae69b3f0) (by decide) (by decide)

def cea39427a1131a740 : Rule (edge ce52479dcfc03f90c) :=
  labelled_rule ce52479dcfc03f90c cf9159156318b8aec c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @caa9ac19e55c0cf02) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9bb9ca23a86039fa : Rule (edge cc5147e45f0c213a6) :=
  labelled_rule cc5147e45f0c213a6 cf057b2a3e05d5e74 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cc882245f37ed3210) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ccf4e35dafcc887fe : PortOrder.Rule (edge c4c369430097f44ef) :=
  PortOrder.labelled c4c369430097f44ef (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4c369430097f44ef.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccafaf2bf6f9ea6d0 : PortOrder.Rule (edge c2a2ffa862aea7601) :=
  PortOrder.labelled c2a2ffa862aea7601 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2a2ffa862aea7601.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cee18b090a9b79398 : PortOrder.Rule (edge c84c7cb135c708918) :=
  PortOrder.labelled c84c7cb135c708918 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c84c7cb135c708918.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c677b52ceae960c9d c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc67559231c3aaabb : PortOrder.Rule (edge c86bfc3ed26eb7a3e) :=
  PortOrder.labelled c86bfc3ed26eb7a3e (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c86bfc3ed26eb7a3e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c677b52ceae960c9d c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb28263a7b541265b : PortOrder.Rule (edge c49ff0b42b1625909) :=
  PortOrder.labelled c49ff0b42b1625909 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c49ff0b42b1625909.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c677b52ceae960c9d c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb3f319f936210ca3 : PortOrder.Rule (edge cf63568bdeb8e6784) :=
  PortOrder.labelled cf63568bdeb8e6784 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf63568bdeb8e6784.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c677b52ceae960c9d c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2ab155cbd236c278 : PortOrder.Rule (edge c5978c1f8f9a46179) :=
  PortOrder.labelled c5978c1f8f9a46179 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5978c1f8f9a46179.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c677b52ceae960c9d c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7b2ab08eac3235e3 : PortOrder.Rule (edge c187a259800ffd488) :=
  PortOrder.labelled c187a259800ffd488 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c677b52ceae960c9d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c187a259800ffd488.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c677b52ceae960c9d c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c34ce57421c8bfaaa : Rule (edge c0b26b12677e77dd0) :=
  labelled_rule c0b26b12677e77dd0 cf1b964e4ef9b392e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @ca63f760a88837e76) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c984ad1845a7ffcd3 : Rule (edge c7ce723727a6da5ac) :=
  labelled_rule c7ce723727a6da5ac c506505ea77394bb5 c2db9dc466ab704c7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c9318bd7c00bb9b37) (by decide) (by decide)

theorem c1833265cb09e1a15 : Universal (edge c22ecd09ed51dfb0a) 17 :=
  combine_pieces c22ecd09ed51dfb0a c7f26bb9220e70106 c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

theorem c791b12ad04290079 : Universal (edge cb6923bc2b7f73fab) 18 :=
  combine_pieces cb6923bc2b7f73fab c7517c4eb6b9365ab c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

def ce649010dbd4e11c6 : Rule (edge c6f55f32aff069fa4) :=
  labelled_rule c6f55f32aff069fa4 c1fbf6d32ad0cb882 cfa122af219690bfc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cb9ea8b28f7e03af2) (by exact @cf90edb6c78a2e02f) (by decide) (by decide)

theorem c6f647bf482c83273 : Universal (edge ce8b909066ad5d0eb) 19 :=
  combine_pieces ce8b909066ad5d0eb c69d8d0d152c89ee5 c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @cc9f72d394a53c4be) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

theorem cfb9fb0f1ed26a933 : Universal (edge c4ea8858c7f33a06a) 20 :=
  by_window ([cea27357b0e84f54b, cbd547948bacbfc61] : List (Rule (edge c4ea8858c7f33a06a))).get 20 6 0 (by decide) (by decide)

theorem c116c1f1c82b7fd10 : Universal (edge c3c411199a55fbbd8) 20 :=
  combine_pieces c3c411199a55fbbd8 c014a5221047c15a2 c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @cc8b27ec988f3f5f0) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

noncomputable def cc8987b14368cbf7c : PortOrder.Rule (edge c857cb926cca15804) :=
  PortOrder.labelled c857cb926cca15804 (PortOrder.four 3 0 15 0) (PortOrder.four 4 0 16 0) (PortOrder.four 19 0 16 0)
    (PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 c9b63a57f3f0c70b2 c506505ea77394bb5) (PortOrder.four_bounds c6908af8c87dfe9b6 c506505ea77394bb5 c9b63a57f3f0c70b2 c506505ea77394bb5 (by exact @cad6b16d14ebaaee9) (by exact @c7227043c9b76d235) (by exact @c6e26dfce89c83e29) (by exact @c7227043c9b76d235))
    c160dd9971e538aeb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c857cb926cca15804.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 c9b63a57f3f0c70b2 c506505ea77394bb5) p)) (c160dd9971e538aeb e.1) (c160dd9971e538aeb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cbda3d0cc6a150b80 : Universal (edge c980369e05ed639a9) 21 :=
  combine_pieces c980369e05ed639a9 cc41115d31640a09c c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 12 (by exact @c531d89ddfd732936) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

theorem c2bf6318fa4033346 : Universal (edge c5d3adb4b760938f1) 17 :=
  combine_pieces c5d3adb4b760938f1 caa9b670edd814cb1 cdf98263e0f8de330 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    6 13 (by exact @c834a1ebfbea65086) (by exact @ca1ba7386ee95a2b2) (by decide) (by decide)

def c3daf32b98ee9b827 : Rule (edge cd54bb3a8e6789bc9) :=
  labelled_rule cd54bb3a8e6789bc9 ce08d0261aee4e68d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cbb9092c6787bb02b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc41fe9c41518428e : Rule (edge cfad0b32d153015d7) :=
  labelled_rule cfad0b32d153015d7 c333a878e83ea8d96 cdba9a600805983a8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c8f3f0ede237b1934) (by decide) (by decide)

theorem c85f02567cc3e2596 : Universal (edge cea9261e745a812cf) 13 :=
  by_window ([c7bd59ddb408c9f9d, cdcd498e06ad179f9, c5495ea34dd80ae32] : List (Rule (edge cea9261e745a812cf))).get 13 0 6 (by decide) (by decide)

def c013e568af75c28cc : Rule (edge c74980c6c5e72395b) :=
  labelled_rule c74980c6c5e72395b cdf98263e0f8de330 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @ca1ba7386ee95a2b2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca97b77c0e8afd5bd : Universal (edge c3915638b820f4a9d) 18 :=
  combine_pieces c3915638b820f4a9d ca282e1e1c9e3dbd2 c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 12 (by exact @cc5ecbedd8b054a9b) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

def c562ec5abea141acb : Rule (edge c7f0d9d41034f0264) :=
  labelled_rule c7f0d9d41034f0264 c4038fb9b25c265fd cdba9a600805983a8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c8f3f0ede237b1934) (by decide) (by decide)

theorem ca85c91b1deaf68ab : Universal (edge c632f9bfa9345e375) 16 :=
  combine_pieces c632f9bfa9345e375 c3f3bc9d27c8e2997 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @c57823b3789e2196f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c2a419ea2660e0679 : Universal (edge c2608739a82ffa744) 19 :=
  combine_pieces c2608739a82ffa744 c7ee418bb889beef0 c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @cb03968306f208b9c) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

def c41c92524840fab26 : Rule (edge c83b7d2ef011c58c9) :=
  labelled_rule c83b7d2ef011c58c9 c23c160a343dda29e cdba9a600805983a8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c8f3f0ede237b1934) (by decide) (by decide)

theorem cf6753a6e75ad8975 : Universal (edge c46e7c36033359cc1) 17 :=
  by_window ([c7a7cef0791716079, c48e99616b1736b84] : List (Rule (edge c46e7c36033359cc1))).get 17 5 0 (by decide) (by decide)

theorem cb3c385895254840b : Universal (edge cd59d0bf79f885cb9) 20 :=
  combine_pieces cd59d0bf79f885cb9 c7f27ef9b1f26ba5f c677b52ceae960c9d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c5386fa7250073d7f) (by exact @c7649ea28c5f1cbfb) (by decide) (by decide)

noncomputable def c3fc5af4ef8bbd20f : PortOrder.Rule (edge c7830f5e0d1378aad) :=
  PortOrder.labelled c7830f5e0d1378aad (PortOrder.four 3 0 15 0) (PortOrder.four 4 0 16 0) (PortOrder.four 19 0 16 0)
    (PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 c88ccfe635dff1ff0 c506505ea77394bb5) (PortOrder.four_bounds c6908af8c87dfe9b6 c506505ea77394bb5 c88ccfe635dff1ff0 c506505ea77394bb5 (by exact @cad6b16d14ebaaee9) (by exact @c7227043c9b76d235) (by exact @c1369335160cb032c) (by exact @c7227043c9b76d235))
    c160dd9971e538aeb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7830f5e0d1378aad.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 c88ccfe635dff1ff0 c506505ea77394bb5) p)) (c160dd9971e538aeb e.1) (c160dd9971e538aeb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c2ad341af2c0648d4 : Rule (edge cd2361e3a8679521f) :=
  labelled_rule cd2361e3a8679521f c333a878e83ea8d96 c5eda35e51728e661 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cd608e3375151f5e6) (by decide) (by decide)

noncomputable def c9eb9221d204386ef : PortOrder.Rule (edge c07170a50c7c2d57b) :=
  PortOrder.labelled c07170a50c7c2d57b (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c07170a50c7c2d57b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cda602f5ea167220b : PortOrder.Rule (edge c07170a50c7c2d57b) :=
  PortOrder.labelled c07170a50c7c2d57b (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c07170a50c7c2d57b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c51afba2526c7e2ae : Rule (edge c052a29ac1a5d3e1f) :=
  labelled_rule c052a29ac1a5d3e1f c4038fb9b25c265fd c5eda35e51728e661 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cd608e3375151f5e6) (by decide) (by decide)

noncomputable def c0628405c6bac6eaf : PortOrder.Rule (edge c70f3e1e20959581e) :=
  PortOrder.labelled c70f3e1e20959581e (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70f3e1e20959581e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccccf285307bdc2f8 : PortOrder.Rule (edge c70f3e1e20959581e) :=
  PortOrder.labelled c70f3e1e20959581e (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70f3e1e20959581e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c677b52ceae960c9d c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4e9b08a917f2dfb6 : Universal (edge c971c9f147fe976f1) 16 :=
  by_window ([ca58f5ef07e86ac03, cccef4495064fd81e, ced336cc839f6d0cc] : List (Rule (edge c971c9f147fe976f1))).get 16 0 7 (by decide) (by decide)

def cb3b6d9dea65dc5f1 : Rule (edge c6649d0dbf2d7e9fd) :=
  labelled_rule c6649d0dbf2d7e9fd c1fbf6d32ad0cb882 c212739109ee195e0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 17 (by exact @cb9ea8b28f7e03af2) (by exact @c6986d309f642aaca) (by decide) (by decide)

noncomputable def c460d90e1d0b7ad57 : PortOrder.Rule (edge cb94126345cb9324c) :=
  PortOrder.labelled cb94126345cb9324c (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb94126345cb9324c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccc7d2727c098cb00 : PortOrder.Rule (edge cb94126345cb9324c) :=
  PortOrder.labelled cb94126345cb9324c (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c7649ea28c5f1cbfb) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb94126345cb9324c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c677b52ceae960c9d c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc2a3142f9472b410 : Rule (edge cc729fcb190d571fc) :=
  labelled_rule cc729fcb190d571fc c89b3f15d881119c2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @ca57131301a03d7b5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c312723d0027e7105 : Rule (edge cce5ed9f6e98f6257) :=
  labelled_rule cce5ed9f6e98f6257 c003055e423ecf131 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @ce77340953530913c) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c96f388293a11d02c : PortOrder.Rule (edge c173ca9b6b1d7dd9f) :=
  PortOrder.labelled c173ca9b6b1d7dd9f (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c173ca9b6b1d7dd9f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf4e181263d21dcb4 : PortOrder.Rule (edge ce42011e9f9e7f2cc) :=
  PortOrder.labelled ce42011e9f9e7f2cc (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce42011e9f9e7f2cc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3dcb56629a292ebd : PortOrder.Rule (edge cb2b67d78d2e447de) :=
  PortOrder.labelled cb2b67d78d2e447de (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb2b67d78d2e447de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8a104029789883c8 : PortOrder.Rule (edge c3fe4d34945c0676c) :=
  PortOrder.labelled c3fe4d34945c0676c (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3fe4d34945c0676c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6e87f6bfb66af3f5 : PortOrder.Rule (edge cdd0d1a567a261d5c) :=
  PortOrder.labelled cdd0d1a567a261d5c (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdd0d1a567a261d5c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2145e33437bf8981 : PortOrder.Rule (edge cc70ba97c5404b7ce) :=
  PortOrder.labelled cc70ba97c5404b7ce (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc70ba97c5404b7ce.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceca424f112b25c98 : PortOrder.Rule (edge cbd7c14cdbb766ef4) :=
  PortOrder.labelled cbd7c14cdbb766ef4 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbd7c14cdbb766ef4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cce4d390283453b09 : PortOrder.Rule (edge c89fc9544e61f9f36) :=
  PortOrder.labelled c89fc9544e61f9f36 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c89fc9544e61f9f36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c922d7b0f348a2bf7 : Universal (edge c4f2e55b7a784c25f) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4f2e55b7a784c25f))).get ([ca458234942ed80f5] : List (PortOrder.Rule (edge c4f2e55b7a784c25f))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def c4e0e37224b15cc9c : PortOrder.Rule (edge c77fe58373080b69a) :=
  PortOrder.labelled c77fe58373080b69a (PortOrder.four 0 2 13 0) (PortOrder.four 0 2 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c6db4c105a3af3fcb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c6db4c105a3af3fcb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c9e52ec18dd8477e1) (by exact @c7227043c9b76d235))
    c473dc19c7c7c5395 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c77fe58373080b69a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c6db4c105a3af3fcb c506505ea77394bb5) p)) (c473dc19c7c7c5395 e.1) (c473dc19c7c7c5395 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ce2dee3b0b8ba5f87 : Rule (edge c14744918a1aa22a1) :=
  labelled_rule c14744918a1aa22a1 c39a70d8ca2dfa107 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @caedd790014af63bc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c628a790feb2fad67 : Universal (edge cb9631ee6a3b003a4) 16 :=
  combine_pieces cb9631ee6a3b003a4 cfe5216a590f46492 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @c66fdddda71b526ce) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c9d88b4a7c8de5f3d : Rule (edge c138fb6c82ec67adf) :=
  labelled_rule c138fb6c82ec67adf cc2c22b08e8f2b011 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @cc32c0ec9643ad4b8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8e8106048fe74d80 : Universal (edge cb8d2493fb823c366) 18 :=
  combine_pieces cb8d2493fb823c366 ce25cbce3c0f1f0b8 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @c09ee4d533082214e) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

noncomputable def cc06b55e961db7ef3 : PortOrder.Rule (edge c8461588ef5e3c96d) :=
  PortOrder.labelled c8461588ef5e3c96d (PortOrder.four 0 2 17 0) (PortOrder.four 0 2 19 0) (PortOrder.four 0 19 19 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c44fcad4e969bd31e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c44fcad4e969bd31e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c5a879ae19e33b8fb) (by exact @c7227043c9b76d235))
    cd65473bb055b3354 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8461588ef5e3c96d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c44fcad4e969bd31e c506505ea77394bb5) p)) (cd65473bb055b3354 e.1) (cd65473bb055b3354 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c69abfa65809d3125 : PortOrder.Rule (edge c5ac40efc03c708f8) :=
  PortOrder.labelled c5ac40efc03c708f8 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cfe6173e6c623ddb6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cfe6173e6c623ddb6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5c36ee89e8b864fb) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5ac40efc03c708f8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cfe6173e6c623ddb6 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3bfc0c43cd41a09d : PortOrder.Rule (edge c5ac40efc03c708f8) :=
  PortOrder.labelled c5ac40efc03c708f8 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5ac40efc03c708f8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceb48cb1fa4ffb58a : PortOrder.Rule (edge c5ac40efc03c708f8) :=
  PortOrder.labelled c5ac40efc03c708f8 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5ac40efc03c708f8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1388b7075151c5aa : PortOrder.Rule (edge c1267e58499b0f923) :=
  PortOrder.labelled c1267e58499b0f923 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5b36bd51447a1b25 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5b36bd51447a1b25 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca9873ade3cbefe24) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1267e58499b0f923.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5b36bd51447a1b25 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb8a961ffd2610c8b : PortOrder.Rule (edge c1267e58499b0f923) :=
  PortOrder.labelled c1267e58499b0f923 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1267e58499b0f923.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c522a20b4539fe559 : PortOrder.Rule (edge c1267e58499b0f923) :=
  PortOrder.labelled c1267e58499b0f923 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1267e58499b0f923.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0f51d7e99ac21224 : PortOrder.Rule (edge c03dea87f1f3d0fb4) :=
  PortOrder.labelled c03dea87f1f3d0fb4 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ced680092e47aa9d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ced680092e47aa9d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c77e12df4bdd70557) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c03dea87f1f3d0fb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ced680092e47aa9d6 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5e91494f18bda6a4 : PortOrder.Rule (edge c03dea87f1f3d0fb4) :=
  PortOrder.labelled c03dea87f1f3d0fb4 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c03dea87f1f3d0fb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c75b4fbe060b54d29 : PortOrder.Rule (edge c03dea87f1f3d0fb4) :=
  PortOrder.labelled c03dea87f1f3d0fb4 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c03dea87f1f3d0fb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5d3e8b2a14692592 : PortOrder.Rule (edge c1cebde865828a02f) :=
  PortOrder.labelled c1cebde865828a02f (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb4ed5ad5bcbc7d8c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cb4ed5ad5bcbc7d8c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cf6cb1c5c8cba97ed) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1cebde865828a02f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb4ed5ad5bcbc7d8c c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3424a847cab45a1b : PortOrder.Rule (edge c1cebde865828a02f) :=
  PortOrder.labelled c1cebde865828a02f (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1cebde865828a02f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c492db94055aaa6bb : PortOrder.Rule (edge c1cebde865828a02f) :=
  PortOrder.labelled c1cebde865828a02f (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1cebde865828a02f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6a0c0ea77df01778 : PortOrder.Rule (edge c81be4dd09b65fd63) :=
  PortOrder.labelled c81be4dd09b65fd63 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c81be4dd09b65fd63.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c073322160b16ef25 : PortOrder.Rule (edge c81be4dd09b65fd63) :=
  PortOrder.labelled c81be4dd09b65fd63 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c81be4dd09b65fd63.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb429f240aba9589f : PortOrder.Rule (edge c58cc98b82e274262) :=
  PortOrder.labelled c58cc98b82e274262 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c70189e8ab2b05af0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c70189e8ab2b05af0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cd9ef97b10a637052) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c58cc98b82e274262.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c70189e8ab2b05af0 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3cffde282416e67e : PortOrder.Rule (edge c58cc98b82e274262) :=
  PortOrder.labelled c58cc98b82e274262 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c58cc98b82e274262.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdfef4ff7c3d3cff8 : PortOrder.Rule (edge c58cc98b82e274262) :=
  PortOrder.labelled c58cc98b82e274262 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c58cc98b82e274262.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfd8baf1116035039 : PortOrder.Rule (edge caaea87f183780c0a) :=
  PortOrder.labelled caaea87f183780c0a (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c1df64c1ae5b6cafc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c1df64c1ae5b6cafc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca923cd1899ba2a6e) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caaea87f183780c0a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c1df64c1ae5b6cafc c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c30423ac54c105dba : PortOrder.Rule (edge caaea87f183780c0a) :=
  PortOrder.labelled caaea87f183780c0a (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caaea87f183780c0a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5a6210b78da5d5dc : PortOrder.Rule (edge caaea87f183780c0a) :=
  PortOrder.labelled caaea87f183780c0a (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caaea87f183780c0a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd12bda6459fe264c : PortOrder.Rule (edge cc1b0d4df42ac41c5) :=
  PortOrder.labelled cc1b0d4df42ac41c5 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c0c0ec6d4dfde274f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c0c0ec6d4dfde274f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c4fb008811679c2d5) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc1b0d4df42ac41c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c0c0ec6d4dfde274f c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c42736f14a8adef5e : PortOrder.Rule (edge cc1b0d4df42ac41c5) :=
  PortOrder.labelled cc1b0d4df42ac41c5 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc1b0d4df42ac41c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c299fae0cc7f9eec0 : PortOrder.Rule (edge cc1b0d4df42ac41c5) :=
  PortOrder.labelled cc1b0d4df42ac41c5 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc1b0d4df42ac41c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c38ebbce1bf8b9b0e : PortOrder.Rule (edge c6b85b904fd4cbcf6) :=
  PortOrder.labelled c6b85b904fd4cbcf6 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c506251a8e6bfb526 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c506251a8e6bfb526 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5c99dd09c3df8e18) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6b85b904fd4cbcf6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c506251a8e6bfb526 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c78daa322f162a5e8 : PortOrder.Rule (edge c6b85b904fd4cbcf6) :=
  PortOrder.labelled c6b85b904fd4cbcf6 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6b85b904fd4cbcf6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6e2fe9d07519126c : PortOrder.Rule (edge c6b85b904fd4cbcf6) :=
  PortOrder.labelled c6b85b904fd4cbcf6 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c62dabae69e4b452e) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6b85b904fd4cbcf6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83d24d45fb6d6aa8 c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6ba4e702671358a0 : PortOrder.Rule (edge cb62b9c000b7943bf) :=
  PortOrder.labelled cb62b9c000b7943bf (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb62b9c000b7943bf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd0358b0ca59544ce : PortOrder.Rule (edge c326c90554012d04c) :=
  PortOrder.labelled c326c90554012d04c (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c326c90554012d04c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb3247255cd5a616a : PortOrder.Rule (edge c228a1f41f00e0708) :=
  PortOrder.labelled c228a1f41f00e0708 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c228a1f41f00e0708.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c60b5b61dad8638ec c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8e22bfc8ee7a8f68 : PortOrder.Rule (edge c41d25b2f3c2c37b4) :=
  PortOrder.labelled c41d25b2f3c2c37b4 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41d25b2f3c2c37b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c60b5b61dad8638ec c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3b290c9a90b0f072 : PortOrder.Rule (edge ca5523d9e5f639853) :=
  PortOrder.labelled ca5523d9e5f639853 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca5523d9e5f639853.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c60b5b61dad8638ec c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c86c1ad8f289e3c54 : PortOrder.Rule (edge ceda3daa58542b8b0) :=
  PortOrder.labelled ceda3daa58542b8b0 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceda3daa58542b8b0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c60b5b61dad8638ec c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9e7bd1142dfa1b38 : PortOrder.Rule (edge cae8e771e8ae879b5) :=
  PortOrder.labelled cae8e771e8ae879b5 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cae8e771e8ae879b5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c60b5b61dad8638ec c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccbd5e6dd4c67c725 : PortOrder.Rule (edge cfb422857d0647108) :=
  PortOrder.labelled cfb422857d0647108 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c60b5b61dad8638ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfb422857d0647108.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c60b5b61dad8638ec c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4aff68cff008f2f0 : Universal (edge cc5c35e4c9dac5f22) 18 :=
  LeafCertificates.relabel cc5c35e4c9dac5f22 cce23e06ab78e5a3c ([6, 5, 7, 8, 10, 9, 11, 12, 1, 2, 3, 4, 13, 0, 14, 15, 16]).get false (by decide) (by decide) (by exact @c9b488b6993484434) (by decide)

def c9f7628d4e7fc6d6d : Rule (edge c3e30a50faed50d9f) :=
  labelled_rule c3e30a50faed50d9f c3e1c9a009ddd120f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @c8c6cb9f7ef8b203e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c18fbe7bb42a4d4dc : Rule (edge c784fbbd26d401330) :=
  labelled_rule c784fbbd26d401330 c23c160a343dda29e c3327957577f5c7a5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @cd6ca3a855b3f984c) (by decide) (by decide)

theorem cb54cadf7a4093644 : Universal (edge c7b927846f287557a) 19 :=
  LeafCertificates.relabel c7b927846f287557a c2fdafbb5e313fc9a ([6, 5, 7, 8, 10, 9, 11, 12, 1, 2, 3, 4, 13, 0, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @cada3e6b53e8087f5) (by decide)

def cf47118cb4adfda9a : Rule (edge c34d84f6bae16c5c3) :=
  labelled_rule c34d84f6bae16c5c3 c610b7f39ce6e06a1 c3327957577f5c7a5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @cd6ca3a855b3f984c) (by decide) (by decide)

def c8d3671a772b33629 : Rule (edge c970ad9d0ec5ad57c) :=
  labelled_rule c970ad9d0ec5ad57c c8fc51f7eb37c7936 c3327957577f5c7a5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @cd6ca3a855b3f984c) (by decide) (by decide)

noncomputable def cfdbd94f8b95f6686 : PortOrder.Rule (edge cd34f28332f4022aa) :=
  PortOrder.labelled cd34f28332f4022aa (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5173168a63198406 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5173168a63198406 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6580d5a1887dc6b3) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd34f28332f4022aa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5173168a63198406 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4835bacb8608e54d : PortOrder.Rule (edge cd34f28332f4022aa) :=
  PortOrder.labelled cd34f28332f4022aa (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd34f28332f4022aa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cba7a57d9783b3d29 : PortOrder.Rule (edge cd34f28332f4022aa) :=
  PortOrder.labelled cd34f28332f4022aa (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd34f28332f4022aa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced5d7d4dd4a72046 : PortOrder.Rule (edge c0c68608fe457f9b7) :=
  PortOrder.labelled c0c68608fe457f9b7 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5f6e2cbf0d5a982e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5f6e2cbf0d5a982e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cff8702c8a449c072) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0c68608fe457f9b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5f6e2cbf0d5a982e c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca5d599e2a7cc179f : PortOrder.Rule (edge c0c68608fe457f9b7) :=
  PortOrder.labelled c0c68608fe457f9b7 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0c68608fe457f9b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd1b73bea52b9f69e : PortOrder.Rule (edge c0c68608fe457f9b7) :=
  PortOrder.labelled c0c68608fe457f9b7 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0c68608fe457f9b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0ba8027224ad8811 : PortOrder.Rule (edge cb0b620a5f2dacb05) :=
  PortOrder.labelled cb0b620a5f2dacb05 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c167e44f77ce5f822 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c167e44f77ce5f822 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c21bab1773248948c) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb0b620a5f2dacb05.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c167e44f77ce5f822 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c116608d79ce64867 : PortOrder.Rule (edge cb0b620a5f2dacb05) :=
  PortOrder.labelled cb0b620a5f2dacb05 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb0b620a5f2dacb05.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cff1f82667e3bb5b7 : PortOrder.Rule (edge cb0b620a5f2dacb05) :=
  PortOrder.labelled cb0b620a5f2dacb05 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb0b620a5f2dacb05.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9d9bf112f445ff50 : PortOrder.Rule (edge cb964ee2646323029) :=
  PortOrder.labelled cb964ee2646323029 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5c90f653220c0779 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5c90f653220c0779 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c1ca8a983483bb8f4) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb964ee2646323029.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5c90f653220c0779 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c50f14da93826a23c : PortOrder.Rule (edge cb964ee2646323029) :=
  PortOrder.labelled cb964ee2646323029 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb964ee2646323029.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5831a006990ec715 : PortOrder.Rule (edge cb964ee2646323029) :=
  PortOrder.labelled cb964ee2646323029 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb964ee2646323029.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7dc46cf070599c2a : PortOrder.Rule (edge c18f68466195f68ba) :=
  PortOrder.labelled c18f68466195f68ba (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c18f68466195f68ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2939d9f7813d3d76 : PortOrder.Rule (edge c18f68466195f68ba) :=
  PortOrder.labelled c18f68466195f68ba (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c18f68466195f68ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c60b5b61dad8638ec c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca6459b8c7c08dd81 : PortOrder.Rule (edge c006bbd549b10d597) :=
  PortOrder.labelled c006bbd549b10d597 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c006bbd549b10d597.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2b7ef4ee5bedca7f : PortOrder.Rule (edge c006bbd549b10d597) :=
  PortOrder.labelled c006bbd549b10d597 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c006bbd549b10d597.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0d2b1a1a9acc1735 : PortOrder.Rule (edge c905895430faa5749) :=
  PortOrder.labelled c905895430faa5749 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce743d0c9cb8b6502 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ce743d0c9cb8b6502 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cce9c0afb84094246) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c905895430faa5749.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce743d0c9cb8b6502 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c85a9be7bdbde8f72 : PortOrder.Rule (edge c905895430faa5749) :=
  PortOrder.labelled c905895430faa5749 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c905895430faa5749.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8746900274f5c9a3 : PortOrder.Rule (edge c905895430faa5749) :=
  PortOrder.labelled c905895430faa5749 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c905895430faa5749.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1d5991b0798d0473 : PortOrder.Rule (edge cd04135f593a57edf) :=
  PortOrder.labelled cd04135f593a57edf (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c76804351f0d60883 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c76804351f0d60883 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c095470d21b3ea8cd) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd04135f593a57edf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c76804351f0d60883 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9a31c7d6c387f794 : PortOrder.Rule (edge cd04135f593a57edf) :=
  PortOrder.labelled cd04135f593a57edf (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd04135f593a57edf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce76eb0cea4a8a75a : PortOrder.Rule (edge cd04135f593a57edf) :=
  PortOrder.labelled cd04135f593a57edf (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd04135f593a57edf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c60b5b61dad8638ec c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce03423264249bb06 : PortOrder.Rule (edge c3cb1bb0189edddbf) :=
  PortOrder.labelled c3cb1bb0189edddbf (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c609709a00509337a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c609709a00509337a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6d042f9ad1f81e7f) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3cb1bb0189edddbf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c609709a00509337a c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb1470a10b0458fb0 : PortOrder.Rule (edge c3cb1bb0189edddbf) :=
  PortOrder.labelled c3cb1bb0189edddbf (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3cb1bb0189edddbf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5d94f273eed85457 : PortOrder.Rule (edge c3cb1bb0189edddbf) :=
  PortOrder.labelled c3cb1bb0189edddbf (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c0aa64fc4194a3cd3) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3cb1bb0189edddbf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c60b5b61dad8638ec c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c4c9ab42c0cffa9f9 : Rule (edge c4dcf4e063083d80b) :=
  labelled_rule c4dcf4e063083d80b c42dfb9361a46d2db c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c6aee46c7da22665f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf9eaeffd38e9c7ae : Rule (edge c6eb20a9c62d1bfdc) :=
  labelled_rule c6eb20a9c62d1bfdc cf0105718836103ec c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cce28012df8d9b447) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c1e036c4df8e54d19 : PortOrder.Rule (edge c2c10978faeb0fde7) :=
  PortOrder.labelled c2c10978faeb0fde7 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2c10978faeb0fde7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c390db0ad2a5d12a6 : PortOrder.Rule (edge c8d288f18fc75a239) :=
  PortOrder.labelled c8d288f18fc75a239 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8d288f18fc75a239.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9e43e2457dcf8767 : PortOrder.Rule (edge c660814aa96058a57) :=
  PortOrder.labelled c660814aa96058a57 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c660814aa96058a57.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

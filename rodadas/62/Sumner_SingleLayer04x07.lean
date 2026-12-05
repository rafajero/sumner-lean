import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x04
import Sumner_SingleLayer03x05

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def c66ccada0c149400e : PortOrder.Rule (edge c255f4643803f005e) :=
  PortOrder.labelled c255f4643803f005e (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c255f4643803f005e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c25a231d47d9f7c55 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c92217ca3a16f06f3 : PortOrder.Rule (edge c3ed0f59bfbdcde6b) :=
  PortOrder.labelled c3ed0f59bfbdcde6b (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3ed0f59bfbdcde6b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c25a231d47d9f7c55 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8fb9bc02a9251261 : PortOrder.Rule (edge c3fe105d0d3fd89c5) :=
  PortOrder.labelled c3fe105d0d3fd89c5 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3fe105d0d3fd89c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6124d8c728e80fa3 : PortOrder.Rule (edge cb7f53e82d9696629) :=
  PortOrder.labelled cb7f53e82d9696629 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb7f53e82d9696629.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c25a231d47d9f7c55 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd9e3a41944aadb25 : PortOrder.Rule (edge c9b9657bd11d4544a) :=
  PortOrder.labelled c9b9657bd11d4544a (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c83106206266703c2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    c33600490b647b635 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9b9657bd11d4544a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83106206266703c2 c506505ea77394bb5) p)) (c33600490b647b635 e.1) (c33600490b647b635 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cafeed11a719a80d0 : PortOrder.Rule (edge c9b9657bd11d4544a) :=
  PortOrder.labelled c9b9657bd11d4544a (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c77a4184c3f017dd7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9b9657bd11d4544a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c77a4184c3f017dd7 e.1) (c77a4184c3f017dd7 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c21ec8c80b771ce3f : PortOrder.Rule (edge c8bbea5ce06db6323) :=
  PortOrder.labelled c8bbea5ce06db6323 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cadd78277c315770a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cadd78277c315770a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0f4c800f4b48aa6d) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8bbea5ce06db6323.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cadd78277c315770a c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3fdc26ac1cae0530 : PortOrder.Rule (edge c8bbea5ce06db6323) :=
  PortOrder.labelled c8bbea5ce06db6323 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c61f20c3c930b074a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8bbea5ce06db6323.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c61f20c3c930b074a e.1) (c61f20c3c930b074a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c54c2a5b2906d3bc2 : PortOrder.Rule (edge c44cb41554d61ba0d) :=
  PortOrder.labelled c44cb41554d61ba0d (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c729425db41cf7d2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c729425db41cf7d2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c190aefdd11d416b9) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c44cb41554d61ba0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c729425db41cf7d2d c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4ab0e6c6edf5e01b : PortOrder.Rule (edge c44cb41554d61ba0d) :=
  PortOrder.labelled c44cb41554d61ba0d (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c14be5d57cbc2f96c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c44cb41554d61ba0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c14be5d57cbc2f96c e.1) (c14be5d57cbc2f96c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cea832e9280609a62 : PortOrder.Rule (edge c84a23b3ecdf35fd4) :=
  PortOrder.labelled c84a23b3ecdf35fd4 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c238bf872bcf99026 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c238bf872bcf99026 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c61fdcafbeb71fc41) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c84a23b3ecdf35fd4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c238bf872bcf99026 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbf14ebd0dabbad6f : PortOrder.Rule (edge c84a23b3ecdf35fd4) :=
  PortOrder.labelled c84a23b3ecdf35fd4 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c4c3abe54fba9387e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c84a23b3ecdf35fd4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c4c3abe54fba9387e e.1) (c4c3abe54fba9387e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def caaec95962e87de03 : PortOrder.Rule (edge c79bbf33757502abe) :=
  PortOrder.labelled c79bbf33757502abe (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c103e892606c732c5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c103e892606c732c5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3bfb2ec1846f41c1) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79bbf33757502abe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c103e892606c732c5 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc675551e44c576e8 : PortOrder.Rule (edge c79bbf33757502abe) :=
  PortOrder.labelled c79bbf33757502abe (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    cdd3bdbd6e0902591 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79bbf33757502abe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c25a231d47d9f7c55 c506505ea77394bb5) p)) (cdd3bdbd6e0902591 e.1) (cdd3bdbd6e0902591 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce021d7f406c6b40d : PortOrder.Rule (edge c717c69bd2a87f4c3) :=
  PortOrder.labelled c717c69bd2a87f4c3 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c78491d759f146f2c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c78491d759f146f2c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb9595ec9cdce13ad) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c717c69bd2a87f4c3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c78491d759f146f2c c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c446e3eb91f8f3b47 : PortOrder.Rule (edge c717c69bd2a87f4c3) :=
  PortOrder.labelled c717c69bd2a87f4c3 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c832cb0bcc4f86a8b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c717c69bd2a87f4c3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c832cb0bcc4f86a8b e.1) (c832cb0bcc4f86a8b e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2217daf1b2c9b1fd : PortOrder.Rule (edge cad3953225d3016c8) :=
  PortOrder.labelled cad3953225d3016c8 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c595ecadb6481bcd7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c595ecadb6481bcd7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca8580c49788c3709) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad3953225d3016c8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c595ecadb6481bcd7 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c80672b785d6a517d : PortOrder.Rule (edge cad3953225d3016c8) :=
  PortOrder.labelled cad3953225d3016c8 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c56b0b3be4cf3e71e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad3953225d3016c8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5) p)) (c56b0b3be4cf3e71e e.1) (c56b0b3be4cf3e71e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4956999176a85bc1 : PortOrder.Rule (edge cc9860b1ed892170a) :=
  PortOrder.labelled cc9860b1ed892170a (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca88a29abe0508fa5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca88a29abe0508fa5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce276c4fcff498aa7) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc9860b1ed892170a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca88a29abe0508fa5 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7ae4f379a0b86ebc : PortOrder.Rule (edge cc9860b1ed892170a) :=
  PortOrder.labelled cc9860b1ed892170a (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    cdb26fe9ca603234a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc9860b1ed892170a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c25a231d47d9f7c55 c506505ea77394bb5) p)) (cdb26fe9ca603234a e.1) (cdb26fe9ca603234a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd91cedcf0113efd6 : PortOrder.Rule (edge ca56d7cab25e49437) :=
  PortOrder.labelled ca56d7cab25e49437 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7c52d9766cfaffc3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7c52d9766cfaffc3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3b65dd09d5522425) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca56d7cab25e49437.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7c52d9766cfaffc3 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c00e39557b606abfd : PortOrder.Rule (edge ca56d7cab25e49437) :=
  PortOrder.labelled ca56d7cab25e49437 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c25a231d47d9f7c55 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c25a231d47d9f7c55 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c85887d734f67d9e4) (by exact @c7227043c9b76d235))
    c4f64ea979a52786d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca56d7cab25e49437.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c25a231d47d9f7c55 c506505ea77394bb5) p)) (c4f64ea979a52786d e.1) (c4f64ea979a52786d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c31d4f21665902ac8 : Rule (edge cd9bdb2d9f8d6c7ab) :=
  labelled_rule cd9bdb2d9f8d6c7ab c0a42be2bc058ca0e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd27e99bf7c0f5809 : Rule (edge c17de6738a325accf) :=
  labelled_rule c17de6738a325accf cc5c0755c0da504d8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c040ad484d035f5b4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd49d12ef3129f849 : Rule (edge c03fb51eef055ce64) :=
  labelled_rule c03fb51eef055ce64 c6ad94603870a4b97 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c6a481ba74eac0970) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c0c428b3ff2781d28 : PortOrder.Rule (edge c9b9579bdad570d81) :=
  PortOrder.labelled c9b9579bdad570d81 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9b9579bdad570d81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c0a42be2bc058ca0e c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc8236a010cb86383 : PortOrder.Rule (edge cc506c70eafd4b402) :=
  PortOrder.labelled cc506c70eafd4b402 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc506c70eafd4b402.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c0a42be2bc058ca0e c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c12220c84f2cb2035 : PortOrder.Rule (edge c303146e2a0722f99) :=
  PortOrder.labelled c303146e2a0722f99 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c303146e2a0722f99.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c0a42be2bc058ca0e c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc0d06a4530101ae8 : PortOrder.Rule (edge c497bfca60ff3b8f4) :=
  PortOrder.labelled c497bfca60ff3b8f4 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c497bfca60ff3b8f4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb92d3df69c2bd192 : PortOrder.Rule (edge c6ffbb24cca71632e) :=
  PortOrder.labelled c6ffbb24cca71632e (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6ffbb24cca71632e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c0a42be2bc058ca0e c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4b39e00dcfc00cdd : PortOrder.Rule (edge c45ed9493ae589c13) :=
  PortOrder.labelled c45ed9493ae589c13 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca9cc8b2939e13d9a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca9cc8b2939e13d9a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c812c2276c78b8f9c) (by exact @c7227043c9b76d235))
    c33600490b647b635 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c45ed9493ae589c13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca9cc8b2939e13d9a c506505ea77394bb5) p)) (c33600490b647b635 e.1) (c33600490b647b635 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdc7485979ddb8db6 : PortOrder.Rule (edge c45ed9493ae589c13) :=
  PortOrder.labelled c45ed9493ae589c13 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c77a4184c3f017dd7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c45ed9493ae589c13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c77a4184c3f017dd7 e.1) (c77a4184c3f017dd7 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbe5bd1fa13c5c584 : PortOrder.Rule (edge cb17fa92da806dced) :=
  PortOrder.labelled cb17fa92da806dced (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c510112052f3bb32b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c510112052f3bb32b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c49b8c993eed78258) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb17fa92da806dced.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c510112052f3bb32b c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdaa47d53841e03f8 : PortOrder.Rule (edge cb17fa92da806dced) :=
  PortOrder.labelled cb17fa92da806dced (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c61f20c3c930b074a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb17fa92da806dced.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c61f20c3c930b074a e.1) (c61f20c3c930b074a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce7971b9dabffb43f : PortOrder.Rule (edge c9577b1f67485bab1) :=
  PortOrder.labelled c9577b1f67485bab1 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c088466e4cdc5a178 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c088466e4cdc5a178 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3289c76f86c4e6fd) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9577b1f67485bab1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c088466e4cdc5a178 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2d72d315a4879490 : PortOrder.Rule (edge c9577b1f67485bab1) :=
  PortOrder.labelled c9577b1f67485bab1 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c14be5d57cbc2f96c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9577b1f67485bab1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c14be5d57cbc2f96c e.1) (c14be5d57cbc2f96c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c93f55dcc968f23d2 : PortOrder.Rule (edge c0eb1498a6eba35cb) :=
  PortOrder.labelled c0eb1498a6eba35cb (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c05908949cd1025dc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c05908949cd1025dc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c94168513888d3fde) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0eb1498a6eba35cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c05908949cd1025dc c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6e7a7e3cfac4dedb : PortOrder.Rule (edge c0eb1498a6eba35cb) :=
  PortOrder.labelled c0eb1498a6eba35cb (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c4c3abe54fba9387e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0eb1498a6eba35cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c4c3abe54fba9387e e.1) (c4c3abe54fba9387e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdf581eb821574236 : PortOrder.Rule (edge ca664dc3851e85eb7) :=
  PortOrder.labelled ca664dc3851e85eb7 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c59a298d90b08ccda c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c59a298d90b08ccda c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf0eefa8450faa101) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca664dc3851e85eb7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c59a298d90b08ccda c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf8ee7733ad9d03e1 : PortOrder.Rule (edge ca664dc3851e85eb7) :=
  PortOrder.labelled ca664dc3851e85eb7 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    cdd3bdbd6e0902591 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca664dc3851e85eb7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c0a42be2bc058ca0e c506505ea77394bb5) p)) (cdd3bdbd6e0902591 e.1) (cdd3bdbd6e0902591 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c071af0a6afe1c983 : PortOrder.Rule (edge ce85b601d618a7c02) :=
  PortOrder.labelled ce85b601d618a7c02 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c73ffd74a8d219558 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c73ffd74a8d219558 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cfd2d59468f74d01f) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce85b601d618a7c02.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c73ffd74a8d219558 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc7a29fe9b7415e53 : PortOrder.Rule (edge ce85b601d618a7c02) :=
  PortOrder.labelled ce85b601d618a7c02 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c832cb0bcc4f86a8b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce85b601d618a7c02.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c832cb0bcc4f86a8b e.1) (c832cb0bcc4f86a8b e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cac30956a4d30c28d : PortOrder.Rule (edge cca81f5a870448fc2) :=
  PortOrder.labelled cca81f5a870448fc2 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c18cccbb1c7c974d5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c18cccbb1c7c974d5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c285a67b90b07d7c6) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cca81f5a870448fc2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c18cccbb1c7c974d5 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9321612aa4e121d5 : PortOrder.Rule (edge cca81f5a870448fc2) :=
  PortOrder.labelled cca81f5a870448fc2 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c56b0b3be4cf3e71e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cca81f5a870448fc2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5) p)) (c56b0b3be4cf3e71e e.1) (c56b0b3be4cf3e71e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd7b7f927d2fecb2e : PortOrder.Rule (edge c9fd741d1a6a52d19) :=
  PortOrder.labelled c9fd741d1a6a52d19 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca3157e3e9e27ac83 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca3157e3e9e27ac83 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0f55572ee7c14c4a) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9fd741d1a6a52d19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca3157e3e9e27ac83 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd4969dfbaa9e5ac0 : PortOrder.Rule (edge c9fd741d1a6a52d19) :=
  PortOrder.labelled c9fd741d1a6a52d19 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    cdb26fe9ca603234a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9fd741d1a6a52d19.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c0a42be2bc058ca0e c506505ea77394bb5) p)) (cdb26fe9ca603234a e.1) (cdb26fe9ca603234a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2385dec6d7f8f9bf : PortOrder.Rule (edge c533b5ce9952811fa) :=
  PortOrder.labelled c533b5ce9952811fa (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c0a42be2bc058ca0e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c0a42be2bc058ca0e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c5acf7418b9baf734) (by exact @c7227043c9b76d235))
    c4f64ea979a52786d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c533b5ce9952811fa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c0a42be2bc058ca0e c506505ea77394bb5) p)) (c4f64ea979a52786d e.1) (c4f64ea979a52786d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c7836ad977793da7c : Rule (edge c05c9d74c38c34c96) :=
  labelled_rule c05c9d74c38c34c96 c831e6b666eaaef12 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c2e8b254d57feb447) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7cda2734d4c5b791 : Rule (edge cb9684a1cc0c021bc) :=
  labelled_rule cb9684a1cc0c021bc c4892f094c41481b4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c7ccc98f528323dee) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cd141b67d64ce7f0a : PortOrder.Rule (edge ce22b891a0d68c578) :=
  PortOrder.labelled ce22b891a0d68c578 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce22b891a0d68c578.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb987cf4ff25844fa : PortOrder.Rule (edge ce69e4beb7d3152d0) :=
  PortOrder.labelled ce69e4beb7d3152d0 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c83106206266703c2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce69e4beb7d3152d0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c83106206266703c2 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c85777843f6464dc8 : PortOrder.Rule (edge cfd3921f0d1ff1c98) :=
  PortOrder.labelled cfd3921f0d1ff1c98 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c83106206266703c2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfd3921f0d1ff1c98.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c83106206266703c2 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfe54c43a14267163 : PortOrder.Rule (edge c57f07bee95200cf1) :=
  PortOrder.labelled c57f07bee95200cf1 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c83106206266703c2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c57f07bee95200cf1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c83106206266703c2 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c36b8253545b46921 : PortOrder.Rule (edge c559d0095250c11e0) :=
  PortOrder.labelled c559d0095250c11e0 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c83106206266703c2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c559d0095250c11e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c83106206266703c2 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cee67873ff8a7c551 : Universal (edge c690222906c16bc86) 15 :=
  combine_pieces c690222906c16bc86 c39922b1b82fd3bdd c14a81d9dcc03664d ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @ce9d6eafb4a63afd9) (by decide) (by decide)

def c05d895f11c741963 : Rule (edge c3ee4b267a2f89d9e) :=
  labelled_rule c3ee4b267a2f89d9e c1c63e9a2c458a2c4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c8c2a5abebbf0662f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8ab3d5fec368a15a : Rule (edge ccc8f05f095bf158a) :=
  labelled_rule ccc8f05f095bf158a c14a81d9dcc03664d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @ce9d6eafb4a63afd9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb83aff849a713110 : Universal (edge c52f8f767734064ff) 17 :=
  combine_pieces c52f8f767734064ff cab09b8411fb99fe2 c83106206266703c2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4]).get
    7 12 (by exact @c30a81c0e10b8ef08) (by exact @c46b9da885b877965) (by decide) (by decide)

def cbc16a4146aa97492 : Rule (edge c8e2bd6d8ac3ffc99) :=
  labelled_rule c8e2bd6d8ac3ffc99 ce74ac45d4b5323b4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c48a821340b4dcc19) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8332a788520936b4 : Universal (edge c12c88b8ffc33607b) 18 :=
  ScoreSeed.by_scores ([c3a1b6958dc735a23, c9f8f1937cef72658, c8efac301bf6f2b72] : List (Rule (edge c12c88b8ffc33607b))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge c12c88b8ffc33607b) (E:=edge c7ebfed5d8fd24909) (by decide) c5a64873c9b77e2d8 (by decide))

theorem cedcc60275fe7adac : Universal (edge cfb9a028e9df6ba5e) 18 :=
  combine_pieces cfb9a028e9df6ba5e ca282e1e1c9e3dbd2 c83106206266703c2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    9 12 (by exact @cc5ecbedd8b054a9b) (by exact @c46b9da885b877965) (by decide) (by decide)

theorem cf97cd8e6cb83fb58 : Universal (edge c9184dcce5ecca8a7) 17 :=
  combine_pieces c9184dcce5ecca8a7 ca282e1e1c9e3dbd2 c14a81d9dcc03664d ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    9 11 (by exact @cc5ecbedd8b054a9b) (by exact @ce9d6eafb4a63afd9) (by decide) (by decide)

theorem c8b9bc510a9f703fa : Universal (edge cf02737fed850a3e8) 19 :=
  combine_pieces cf02737fed850a3e8 c7ee418bb889beef0 c83106206266703c2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @cb03968306f208b9c) (by exact @c46b9da885b877965) (by decide) (by decide)

theorem c6d8d917423ee9cb1 : Universal (edge ce24c4d85b1fb955b) 17 :=
  combine_pieces ce24c4d85b1fb955b c6c3316ce2b838189 c83106206266703c2 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 3, .inl 4]).get
    7 12 (by exact @c86bb281a07ad575a) (by exact @c46b9da885b877965) (by decide) (by decide)

def ccc96a6bad961d5e4 : Rule (edge c8ccb0781da2b8cee) :=
  labelled_rule c8ccb0781da2b8cee c3135f75b4123dd5c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c6d8b28bd4eb669d9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc1692d092e2e2b3d : Rule (edge c73ee608366e7c3db) :=
  labelled_rule c73ee608366e7c3db cabd6dcd9af3f26e4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c11b224d17d4a9992) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cd0b6ffa1101f59ef : PortOrder.Rule (edge cd45841132a5a38f3) :=
  PortOrder.labelled cd45841132a5a38f3 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    c40e00e120ef7d84f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd45841132a5a38f3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5) p)) (c40e00e120ef7d84f e.1) (c40e00e120ef7d84f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5875a6d246c7058b : PortOrder.Rule (edge cd45841132a5a38f3) :=
  PortOrder.labelled cd45841132a5a38f3 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235))
    c40e00e120ef7d84f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd45841132a5a38f3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c83106206266703c2 c506505ea77394bb5) p)) (c40e00e120ef7d84f e.1) (c40e00e120ef7d84f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca6d882e1cb0d2eb5 : Universal (edge c9b15bf978d48d3c1) 24 := by
  intro V _ R law room; exact single c8a520f20ad83d261 R law (by change 24≤_; omega)

def cc668c8a432831887 : Rule (edge ccfe13069b077e2d4) :=
  labelled_rule ccfe13069b077e2d4 cec1a123627e2b71a c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cff61284df1b598a5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd8655387a1fdd24c : Universal (edge c62888cf5d3a65f60) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c62888cf5d3a65f60))).get ([c8f5f283a4ea170ab] : List (PortOrder.Rule (edge c62888cf5d3a65f60))).get 28 14 (by decide) (by decide) (by decide)

theorem cee912aa461a62e5e : Universal (edge c20ec069b7e68aaab) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c20ec069b7e68aaab))).get ([c4f568e2b9ec6d3b4] : List (PortOrder.Rule (edge c20ec069b7e68aaab))).get 30 15 (by decide) (by decide) (by decide)

theorem cb4d18bb752750e38 : Universal (edge cb8705b60a163a5cb) 14 :=
  combine_pieces cb8705b60a163a5cb ca64d3b95d4ccd371 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @c4d3c179989e96ead) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cb071df4f49adcf6b : Universal (edge c30bd36c46dc25bc0) 40 :=
  by_window ([cbeb375ed9478bf58, cde8b9f8e9a0c4c08] : List (Rule (edge c30bd36c46dc25bc0))).get 40 0 20 (by decide) (by decide)

def cb0d704bf30195344 : Rule (edge cdd92a483803d22d7) :=
  labelled_rule cdd92a483803d22d7 c3e2bf66ed6b41059 cb0c07b33c59199a0 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem cffd78c4503feb99a : Universal (edge cad1b2706365cedde) 29 :=
  ScoreSeed.by_scores ([c8d7ef2e61f661991, cf57438eb28df1ee9] : List (Rule (edge cad1b2706365cedde))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge cad1b2706365cedde) (E:=edge cc71b92cc13b387ce) (by decide) c4cc74300badf4285 (by decide))

theorem c352897c19da48792 : Universal (edge c0374792c6e479333) 18 :=
  combine_pieces c0374792c6e479333 c4d5763c17e694970 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 10 (by exact @c5d47bae03d533f18) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem cafe4322dc9348968 : Universal (edge c0aefee5c9b140b6a) 19 :=
  combine_pieces c0aefee5c9b140b6a ca8b6a3cbbdf3cb93 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 10 (by exact @ceab3c2c9dd31e21a) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c20e3f80778297c7d : Universal (edge ce701c32a57d663ea) 20 :=
  combine_pieces ce701c32a57d663ea c7efa76190f4c6625 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 10 (by exact @c107925af39f77ddb) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c7f7714dd43d6f092 : Universal (edge c6bba12260d35d081) 21 :=
  combine_pieces c6bba12260d35d081 ccd7727f233932711 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 10 (by exact @c40d5028de3192111) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c44873638dafa7009 : Universal (edge c7b63d82fae9e16c5) 25 :=
  combine_pieces c7b63d82fae9e16c5 c767e3e2cfe3bc60c c5f2da4e15b509d7d ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    16 16 (by exact @c28f1205d3b3c9e32) (by exact @c826d99fbd1d1a0e7) (by decide) (by decide)

theorem c9f6ddf0fb06d4398 : Universal (edge ca97df8f47d07cc69) 18 :=
  combine_pieces ca97df8f47d07cc69 c6a2a73cc69847c07 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 10 (by exact @cd2ff7aa977527d65) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c62068b212fe9ff95 : Universal (edge c7e47e26bfe89a520) 19 :=
  combine_pieces c7e47e26bfe89a520 cbdae09f5d23f3daf c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 10 (by exact @cff8143666cda583a) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c0856fbb73cd326c0 : Universal (edge cb2ae17cae3fd8941) 20 :=
  combine_pieces cb2ae17cae3fd8941 cb437ef57cee460c9 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 10 (by exact @c609b95e552e7cf4d) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem cd6b2dcdf2f659095 : Universal (edge ca826e65963de5a46) 21 :=
  combine_pieces ca826e65963de5a46 c82ad8bd9e11363d3 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 10 (by exact @cfe7e20a02d803e6b) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c89865b5db4beffdb : Universal (edge c1f60b19335bb3d96) 25 :=
  combine_pieces c1f60b19335bb3d96 c767e3e2cfe3bc60c cfe84d1ea04da0720 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    16 16 (by exact @c28f1205d3b3c9e32) (by exact @c137a8c0415131e25) (by decide) (by decide)

def c4ca4f94fb421a37d : Rule (edge c704b553183dc0903) :=
  labelled_rule c704b553183dc0903 c950e2680d78b690a cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem c9bbd573cd6e70f31 : Universal (edge c376b2194cb774065) 19 :=
  combine_pieces c376b2194cb774065 cfe0eaac91aeb3dd8 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 10 (by exact @c239fc06f7f34e465) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem cc88e12b4ec0e5c13 : Universal (edge c2007f0a1985a357d) 20 :=
  combine_pieces c2007f0a1985a357d ceda454f7bf93fa49 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 10 (by exact @cf0886c772354fb69) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c7010dc21e21fe728 : Universal (edge c0f6c2adfbfb9e46f) 21 :=
  combine_pieces c0f6c2adfbfb9e46f c0ae37ef04ff5dc83 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 10 (by exact @c1a8d08634e829ba7) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem cb762605d0c455f68 : Universal (edge c6b93a2d009cb2fe3) 26 :=
  combine_pieces c6b93a2d009cb2fe3 c3ee4f0a90ec480f6 c767e3e2cfe3bc60c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 16 (by exact @c410feed88e155822) (by exact @c28f1205d3b3c9e32) (by decide) (by decide)

theorem cd6bb078b4d5b11af : Universal (edge ce15e06521faa8e4a) 20 :=
  combine_pieces ce15e06521faa8e4a c458979d1229cca63 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 10 (by exact @cef712aba9b3e1779) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem cc53fd727ee93864e : Universal (edge c8418c29745d1df30) 24 :=
  combine_pieces c8418c29745d1df30 c767e3e2cfe3bc60c c215c22f04a64d017 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 15 (by exact @c28f1205d3b3c9e32) (by exact @ca8b08a2e05be6a5a) (by decide) (by decide)

def c20c83c5538d81930 : Rule (edge c2b0a4f1324de279a) :=
  labelled_rule c2b0a4f1324de279a c1a8ea633b57aae9d c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c7bed4b43516fc0d4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s96r0t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 0 0) 29 :=
  SingleCatalog.placed _ ccddf7a3a4c535941 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c85a311c0116526f2) (by decide)

def c54da6e6984c06101 : Rule (edge c046ff8468ba7fa7b) :=
  labelled_rule c046ff8468ba7fa7b c506505ea77394bb5 cfb5f1124bf932da1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1360b786f55e3e27) (by decide) (by decide)

theorem c22e69e680da4eeb6 : Universal (edge c24e7bd595942c921) 19 :=
  combine_pieces c24e7bd595942c921 c7418b8638e50187b c05810d4c6cb6aab5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @cbb14a10011d92a8e) (by exact @cd60cfb390d61a134) (by decide) (by decide)

theorem c1e6b6cbd3809e379 : Universal (edge c90ff034bfcdcb7fc) 20 :=
  combine_pieces c90ff034bfcdcb7fc c7418b8638e50187b c6e34bafdeb072853 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @cbb14a10011d92a8e) (by exact @c2fcc91f334fe277e) (by decide) (by decide)

def c31f6d9bf34b58c6d : Rule (edge cc2259baac7f8356d) :=
  labelled_rule cc2259baac7f8356d c8fc51f7eb37c7936 c2d79b75f07c5da4b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c78ea424d003fae49) (by decide) (by decide)

def c6c8079c85651bfc2 : Rule (edge c9fe27194a80ee331) :=
  labelled_rule c9fe27194a80ee331 c591a805493cda704 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c620d4b60df567e4e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce735a01c5d1b7f2d : Rule (edge c9fe27194a80ee331) :=
  labelled_rule c9fe27194a80ee331 c0ac2352b3caf5ecb c2d79b75f07c5da4b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c78ea424d003fae49) (by decide) (by decide)

def cc70930c86fd5777d : Rule (edge c7333ddd063748a21) :=
  labelled_rule c7333ddd063748a21 c24ffee5d32aab04e c2d79b75f07c5da4b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @c78ea424d003fae49) (by decide) (by decide)

theorem c6c58646b826da528 : Universal (edge c2eff4c8dda52a807) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2eff4c8dda52a807))).get ([c70beca5d8b7e738c, c8b9fd539558a1a09] : List (PortOrder.Rule (edge c2eff4c8dda52a807))).get 31 15 (by decide) (by decide) (by decide)

def c3221e4d0d59679a2 : Rule (edge c9c4b9153c3a248db) :=
  labelled_rule c9c4b9153c3a248db c9ffd27ef87178c1a c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cc8a2caef1fcf26c0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1d60711506e41a88 : Universal (edge c7b961d315a23c063) 13 :=
  combine_pieces c7b961d315a23c063 c59e728f6f1e00491 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @c31a88c7529f49efb) (by exact @c23283b870e88006f) (by decide) (by decide)

def cef94bf927285af2d : Rule (edge c680ae78eb4aa5273) :=
  labelled_rule c680ae78eb4aa5273 c4038fb9b25c265fd cfe3c1e357ba40203 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @ca6b84e6ad335e360) (by decide) (by decide)

theorem cbfed203e8b299e28 : Universal (edge cb4987f3f7d1175e0) 20 :=
  combine_pieces cb4987f3f7d1175e0 c7418b8638e50187b c5ca3a1169b97a03a ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @cbb14a10011d92a8e) (by exact @cda2c51d3fb1e96d5) (by decide) (by decide)

theorem c1b27e4d7d1f3ee83 : Universal (edge c26f6e9f007b1a505) 14 :=
  LeafCertificates.relabel c26f6e9f007b1a505 cc5676bbe70c05cb8 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c4de9d471bab77f2f) (by decide)

theorem ca6787f36166d8e34 : Universal (edge c60615b7de6296139) 22 :=
  combine_pieces c60615b7de6296139 c2d79b75f07c5da4b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c78ea424d003fae49) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c3b860176dd787456 : Universal (edge c739f1ea155e1b1ee) 22 :=
  combine_pieces c739f1ea155e1b1ee c950e2680d78b690a c83f94773871d9189 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 13 (by exact @c36c912e33654c194) (by exact @c2b47d0dc708b7aa6) (by decide) (by decide)

theorem c4b7863f74edf43f8 : Universal (edge c8fde20e6022c4cdd) 19 :=
  combine_pieces c8fde20e6022c4cdd c7418b8638e50187b c76135e14732a3197 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @cbb14a10011d92a8e) (by exact @cae4e3a2605f608b3) (by decide) (by decide)

theorem ca4276cee660a1647 : Universal (edge c0b7cc264a0d0701e) 14 :=
  LeafCertificates.relabel c0b7cc264a0d0701e cf482401a42406b39 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c786ead8c52574a78) (by decide)

theorem c9e7a858da51c63c1 : Universal (edge c7b0d575703289cdb) 22 :=
  combine_pieces c7b0d575703289cdb c2d79b75f07c5da4b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @c78ea424d003fae49) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem s97pruned (j e : ℕ) (small : 12+j<21) (enough : s97coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ce3f9bac61ab73c7b) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb65753d89cd7e614 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cbf2e1a3895f1d38a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb8a5b2f20d243964 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c96ab2aaf934c434e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0dd717827b9f810a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c8d6e31a55bfbd367) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccddf7a3a4c535941 (Sum.elim (Option.elim · 3 ([0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get) ([4, 5, 6]).get) false (by decide) (by decide) (by exact @c85a311c0116526f2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf5700415292a877a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c67870cad848ba525) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c507fc07308a0a654 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c1087a2f633f8b5b2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfb89e5388a3cf64e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cff95ace5593e20c3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4536156cdaf0b5d2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c38a16a13687401a5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd3343cc60ac14998 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb7c52671badbb470) (by omega)

theorem c71abf67cf0096b6a : Universal (edge cef41208a24706474) 31 :=
  ScoreSeed.by_scores ([c0dea0582cfe8a3b0, cea5abb6cddcfe230] : List (Rule (edge cef41208a24706474))).get 31 13 19 (by decide) (PortOrder.turn_middle (D:=edge cef41208a24706474) (E:=edge cecef551d6b26bd0d) (by decide) c64b8044fb5cefac6 (by decide))

theorem cc022d25cb3df6d33 : Universal (edge cf066c467427b3afc) 19 :=
  combine_pieces cf066c467427b3afc c7418b8638e50187b ca5192d89a7c9ab17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @cbb14a10011d92a8e) (by exact @c1082cbc7847640db) (by decide) (by decide)

theorem c6861a92ca36705d3 : Universal (edge c119c23093170293c) 20 :=
  combine_pieces c119c23093170293c c7418b8638e50187b c2a775bed9991a669 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @cbb14a10011d92a8e) (by exact @ca79acec2ec9cb98f) (by decide) (by decide)

theorem c1675dab61732cd21 : Universal (edge caf7b13cdb724edcd) 22 :=
  combine_pieces caf7b13cdb724edcd c83ff3929a3dc0067 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @c6b6d77a3a7fa65e5) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c896d058553d974b6 : Rule (edge cbe1623cbd01f8912) :=
  labelled_rule cbe1623cbd01f8912 c1fb8886c07669cee c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c7f133172e5c312a2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cad54558e8234286f : Rule (edge c25d04055ace3cbe0) :=
  labelled_rule c25d04055ace3cbe0 c333a878e83ea8d96 ce0cff8165979d50e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @ccb26212e61d2daac) (by decide) (by decide)

theorem c587b6782160b08cf : Universal (edge cbff0deadd604f7d6) 15 :=
  combine_pieces cbff0deadd604f7d6 c2d130bf4ea88cfed c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @c6d32b1fbc2ceed17) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cb18949abdfb9e67e : Universal (edge ce96b1e8f0300a14b) 19 :=
  combine_pieces ce96b1e8f0300a14b c7418b8638e50187b ceb34067857ab8f85 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @cbb14a10011d92a8e) (by exact @c33ab4d1a1c487680) (by decide) (by decide)

def c970e1b884b1d4b9f : Rule (edge c216b86360dbfa03e) :=
  labelled_rule c216b86360dbfa03e c4038fb9b25c265fd ce0cff8165979d50e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @ccb26212e61d2daac) (by decide) (by decide)

theorem c632918d4dae8a488 : Universal (edge c1b442b04b463dbb7) 15 :=
  combine_pieces c1b442b04b463dbb7 c9f8b1a303818e329 c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @cf685a89bdfd2fe0c) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c3d882d3d39ec5d8d : Rule (edge c9337a0ebc2a6a7e9) :=
  labelled_rule c9337a0ebc2a6a7e9 c318e866e782d32cc c59e728f6f1e00491 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @cdc2b1b079392c4a9) (by exact @c31a88c7529f49efb) (by decide) (by decide)

def cbe0b17157154569d : Rule (edge c216b86360dbfa03e) :=
  labelled_rule c216b86360dbfa03e c333a878e83ea8d96 c59e728f6f1e00491 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @c31a88c7529f49efb) (by decide) (by decide)

theorem c43d307964f9683e6 : Universal (edge caa3ac81f64e72892) 20 :=
  combine_pieces caa3ac81f64e72892 c7418b8638e50187b c76ca2a0d7426c5f6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @cbb14a10011d92a8e) (by exact @c00a72f8e35bcbdfa) (by decide) (by decide)

theorem cea1bfc4674e7a85e : Universal (edge ce154bd433fc5c277) 22 :=
  combine_pieces ce154bd433fc5c277 cf69b0f820ea9885f c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @cbf048e329767f28e) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c27a7454feaedfaef : Universal (edge c6bb0fc52d3b2f944) 14 :=
  LeafCertificates.relabel c6bb0fc52d3b2f944 c74a5ed8b4549628c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c98d538edd9b064b5) (by decide)

theorem cc28e964dd2a97708 : Universal (edge ce0ecbbfe53e14e36) 19 :=
  combine_pieces ce0ecbbfe53e14e36 c7418b8638e50187b c8a5a38acab8e42e0 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @cbb14a10011d92a8e) (by exact @c39d0b96edeb3da11) (by decide) (by decide)

theorem c2ee8c9373ae57b32 : Universal (edge c2960ea8b1704ed3a) 11 :=
  LeafCertificates.relabel c2960ea8b1704ed3a cf2c3a647995678a4 ([5, 0, 1, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @c7f21c9eab3d1a327) (by decide)

theorem c77a82c690b9da4d1 : Universal (edge c4fcb568217ef66bd) 20 :=
  combine_pieces c4fcb568217ef66bd c7418b8638e50187b cf254655f82f7687a ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @cbb14a10011d92a8e) (by exact @c8967e885553283ec) (by decide) (by decide)

theorem s98pruned (j e : ℕ) (small : 12+j<21) (enough : s98coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ce3f9bac61ab73c7b) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb65753d89cd7e614 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cbf2e1a3895f1d38a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb8a5b2f20d243964 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c96ab2aaf934c434e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0dd717827b9f810a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c8d6e31a55bfbd367) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccddf7a3a4c535941 (Sum.elim (Option.elim · 3 ([0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get) ([4, 5, 6]).get) false (by decide) (by decide) (by exact @c85a311c0116526f2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf5700415292a877a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c67870cad848ba525) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c507fc07308a0a654 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c1087a2f633f8b5b2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfb89e5388a3cf64e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cff95ace5593e20c3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4536156cdaf0b5d2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c38a16a13687401a5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd3343cc60ac14998 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb7c52671badbb470) (by omega)

theorem c8d4eac271f14f9b5 : Universal (edge c9ad4a177f8f2fad2) 22 :=
  LeafCertificates.relabel c9ad4a177f8f2fad2 c2d79b75f07c5da4b ([1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c78ea424d003fae49) (by decide)

theorem cbda331a70f521c12 : Universal (edge c7d67eba4a3b8f32b) 26 :=
  ScoreSeed.by_scores ([cad52683d76aaece7, c6d00d3264a0f63a6] : List (Rule (edge c7d67eba4a3b8f32b))).get 26 12 15 (by decide) ce2cac09439eb8773

theorem ca7adf9b784774ca9 : Universal (edge cdd7efc0a0a8ce39e) 17 :=
  combine_pieces cdd7efc0a0a8ce39e c1a958d0a3ce75655 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    16 8 (by exact @c56b4d29459050a93) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

noncomputable def cc8f47d872fc51139 : PortOrder.Rule (edge c49d9e6a185c8eab4) :=
  PortOrder.labelled c49d9e6a185c8eab4 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c49d9e6a185c8eab4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3ab9b14a98ed8130 : PortOrder.Rule (edge c513b54f0c2fc709d) :=
  PortOrder.labelled c513b54f0c2fc709d (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c513b54f0c2fc709d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c77461f94af6efb2d c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5c5f3a61c03e09bd : PortOrder.Rule (edge c5d9162a1108f83d2) :=
  PortOrder.labelled c5d9162a1108f83d2 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5d9162a1108f83d2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c77461f94af6efb2d c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfb330e58b79b68b9 : PortOrder.Rule (edge c831a8d0c3977a215) :=
  PortOrder.labelled c831a8d0c3977a215 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c831a8d0c3977a215.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c77461f94af6efb2d c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0193f48bb7d5b50e : PortOrder.Rule (edge c25c3d2517b95bb37) :=
  PortOrder.labelled c25c3d2517b95bb37 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c25c3d2517b95bb37.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c77461f94af6efb2d c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0dec11281768167f : PortOrder.Rule (edge ca09621666114eb86) :=
  PortOrder.labelled ca09621666114eb86 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 14 0) (PortOrder.four 0 19 14 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca09621666114eb86.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c77461f94af6efb2d c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc437784e20daf539 : PortOrder.Rule (edge ce7cde7f05c98c434) :=
  PortOrder.labelled ce7cde7f05c98c434 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 14 0) (PortOrder.four 0 20 14 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c77461f94af6efb2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce7cde7f05c98c434.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c77461f94af6efb2d c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c7ae9343e394677b5 : Universal (edge cca5f3e1c1227d7de) 16 :=
  ScoreSeed.by_scores ([c2b0b47c09ae0ab93, cff20751a68087d83, c9b185484f9c2ca5d] : List (Rule (edge cca5f3e1c1227d7de))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge cca5f3e1c1227d7de) (E:=edge c6d23836f127d97fa) (by decide) cba41388d70c956d9 (by decide))

def cba4912fcd04dbdef : Rule (edge cd24ad86af7d56682) :=
  labelled_rule cd24ad86af7d56682 c506505ea77394bb5 ce5b1305787ee279f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cee6b006f3fba8dba) (by decide) (by decide)

theorem c620361d64ec1183f : Universal (edge c4dcbda741d1504ab) 20 :=
  combine_pieces c4dcbda741d1504ab c5ddd5c13f98b8f81 c9d231e36a0aa4edd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 9, .inr 10]).get
    10 14 (by exact @c32a096cfe7a315f3) (by exact @c3a785d7b04137512) (by decide) (by decide)

theorem c7e318e7c43a8e1f1 : Universal (edge ccc02b9a42db07bc7) 14 :=
  LeafCertificates.relabel ccc02b9a42db07bc7 c74a5ed8b4549628c ([8, 4, 5, 6, 7, 0, 1, 2, 3, 9, 10, 11]).get true (by decide) (by decide) (by exact @c98d538edd9b064b5) (by decide)

theorem c05088c031723d83d : Universal (edge c04c5c9c52b59b49a) 21 :=
  combine_pieces c04c5c9c52b59b49a c69d8d0d152c89ee5 c77461f94af6efb2d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 14 (by exact @cc9f72d394a53c4be) (by exact @c378dd8701776011e) (by decide) (by decide)

theorem c581493494abe134c : Universal (edge c7962faee7b14f33a) 22 :=
  combine_pieces c7962faee7b14f33a c014a5221047c15a2 c77461f94af6efb2d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 14 (by exact @cc8b27ec988f3f5f0) (by exact @c378dd8701776011e) (by decide) (by decide)

theorem c1a4ea11666ae92b6 : Universal (edge c66ceda11ba9e10c1) 23 :=
  combine_pieces c66ceda11ba9e10c1 cc41115d31640a09c c77461f94af6efb2d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 14 (by exact @c531d89ddfd732936) (by exact @c378dd8701776011e) (by decide) (by decide)

theorem c865e6f7c932350ea : Universal (edge cd99505026b9f70c0) 17 :=
  combine_pieces cd99505026b9f70c0 c0c45fca790d3561d c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @c93ef76c701161984) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c7577f946640ba685 : Universal (edge c4bc81ae028bf2152) 19 :=
  combine_pieces c4bc81ae028bf2152 c8d09f03e8ac59138 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 6 (by exact @cca6c97a382befc21) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c91740e7904ef73ca : Universal (edge c976563b8576c7d1c) 20 :=
  combine_pieces c976563b8576c7d1c c5ddd5c13f98b8f81 c79f08f56db825979 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 9, .inr 10]).get
    10 14 (by exact @c32a096cfe7a315f3) (by exact @cde59ea4728dbcda0) (by decide) (by decide)

noncomputable def c6e49a6921e379b50 : PortOrder.Rule (edge c0da816f2614446fc) :=
  PortOrder.labelled c0da816f2614446fc (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 14 0) (PortOrder.four 16 17 14 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c77461f94af6efb2d c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    ce19284af8b1b75b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0da816f2614446fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c77461f94af6efb2d c506505ea77394bb5) p)) (ce19284af8b1b75b7 e.1) (ce19284af8b1b75b7 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb3e7e5c19e3b3ff4 : PortOrder.Rule (edge cf1fd83106a3de384) :=
  PortOrder.labelled cf1fd83106a3de384 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 14 0) (PortOrder.four 17 18 14 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c77461f94af6efb2d c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    c98aad133af88dd8f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1fd83106a3de384.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c77461f94af6efb2d c506505ea77394bb5) p)) (c98aad133af88dd8f e.1) (c98aad133af88dd8f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4b24f7b567f6bab1 : Universal (edge ca9bd5403e3252dfd) 23 :=
  combine_pieces ca9bd5403e3252dfd c950e2680d78b690a c77461f94af6efb2d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 14 (by exact @c36c912e33654c194) (by exact @c378dd8701776011e) (by decide) (by decide)

theorem c9ebad78669bf956d : Universal (edge c48f07eb7d658b98c) 17 :=
  combine_pieces c48f07eb7d658b98c ca2bb61f200a52868 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @c78fb8be97969d509) (by exact @c066a270a282d42d0) (by decide) (by decide)

noncomputable def c512ee387d4c814ef : PortOrder.Rule (edge c1ad382fd3def130a) :=
  PortOrder.labelled c1ad382fd3def130a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 14 0) (PortOrder.four 14 16 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    cc4f71e69052c6212 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1ad382fd3def130a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5) p)) (cc4f71e69052c6212 e.1) (cc4f71e69052c6212 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1112490a650fc295 : PortOrder.Rule (edge c1ad382fd3def130a) :=
  PortOrder.labelled c1ad382fd3def130a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 14 0) (PortOrder.four 16 13 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    cc4f71e69052c6212 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1ad382fd3def130a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5) p)) (cc4f71e69052c6212 e.1) (cc4f71e69052c6212 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6a99a69bc68490c7 : PortOrder.Rule (edge cb5fe7bd7ea2ae87a) :=
  PortOrder.labelled cb5fe7bd7ea2ae87a (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 15 17 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    c9b92f1251c3d3d22 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb5fe7bd7ea2ae87a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c77461f94af6efb2d c506505ea77394bb5) p)) (c9b92f1251c3d3d22 e.1) (c9b92f1251c3d3d22 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1d3bfecc4691c3bd : Universal (edge c50dccfd119e682f0) 15 :=
  LeafCertificates.relabel c50dccfd119e682f0 c973175dff893317f ([8, 0, 9, 10, 11, 2, 5, 6, 7, 1, 3, 4]).get true (by decide) (by decide) (by exact @cdce7a2ff4ff3d89f) (by decide)

noncomputable def cab10f894c419735d : PortOrder.Rule (edge cc4a61bbe4ebe3eb4) :=
  PortOrder.labelled cc4a61bbe4ebe3eb4 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 14 0) (PortOrder.four 14 17 14 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    cd356f78a3d44367e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc4a61bbe4ebe3eb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5) p)) (cd356f78a3d44367e e.1) (cd356f78a3d44367e e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c741ce1e872592de2 : PortOrder.Rule (edge cc4a61bbe4ebe3eb4) :=
  PortOrder.labelled cc4a61bbe4ebe3eb4 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 14 0) (PortOrder.four 17 14 14 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c378dd8701776011e) (by exact @c7227043c9b76d235))
    cd356f78a3d44367e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc4a61bbe4ebe3eb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c77461f94af6efb2d c506505ea77394bb5) p)) (cd356f78a3d44367e e.1) (cd356f78a3d44367e e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cc06aafb92110aa79 : Universal (edge c2cc97eeb366fbed2) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2cc97eeb366fbed2))).get ([c5938800d2c632ec9] : List (PortOrder.Rule (edge c2cc97eeb366fbed2))).get 28 14 (by decide) (by decide) (by decide)

theorem c1e69c10224b980e4 : Universal (edge cab9f4f6c9ee7b642) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cab9f4f6c9ee7b642))).get ([c48e31d282f969c5f] : List (PortOrder.Rule (edge cab9f4f6c9ee7b642))).get 30 15 (by decide) (by decide) (by decide)

theorem c2fde4b3f66b5b1b2 : Universal (edge c0b0de2541566d8e9) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0b0de2541566d8e9))).get ([c960f3b044058e2bc] : List (PortOrder.Rule (edge c0b0de2541566d8e9))).get 32 16 (by decide) (by decide) (by decide)

theorem c53466495f2316c3b : Universal (edge c6cc557c23e0b9818) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6cc557c23e0b9818))).get ([c089125b85e24329d] : List (PortOrder.Rule (edge c6cc557c23e0b9818))).get 34 17 (by decide) (by decide) (by decide)

theorem ce8115333549e4fa2 : Universal (edge c765292d38e14360f) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c765292d38e14360f))).get ([c2e0815be84c38ba3] : List (PortOrder.Rule (edge c765292d38e14360f))).get 36 18 (by decide) (by decide) (by decide)

theorem c8c9ca9cd9438d65a : Universal (edge cb0d92f0e0dbae6dc) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb0d92f0e0dbae6dc))).get ([cd302a5b5a28c97f9] : List (PortOrder.Rule (edge cb0d92f0e0dbae6dc))).get 38 19 (by decide) (by decide) (by decide)

theorem c3b950093bc681bf7 : Universal (edge c7f340409e02a53e2) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7f340409e02a53e2))).get ([cf447c933d625d7e9] : List (PortOrder.Rule (edge c7f340409e02a53e2))).get 40 20 (by decide) (by decide) (by decide)

theorem c7b1bbda26e130339 : Universal (edge cde4de4ed59254055) 17 :=
  LeafCertificates.relabel cde4de4ed59254055 c887b73ee979f0159 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @c36186f8c28916b6c) (by decide)

theorem c80706369adcd5921 : Universal (edge c97ac6a861a3f4dc9) 18 :=
  combine_pieces c97ac6a861a3f4dc9 cae44a7f27cdab4cf c7af98a64371cf3d7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ca6fc69eb2a5240a9) (by exact @c8a23c17dd94b1951) (by decide) (by decide)

def c088faf257046f166 : Rule (edge c8519067c82d8b251) :=
  labelled_rule c8519067c82d8b251 c87049e20ffe5183e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c83b0876782e0f0ce) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6c29f9876c062738 : Rule (edge cb01f793886db11b3) :=
  labelled_rule cb01f793886db11b3 cfff6d652619225be c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cf0339aa5a914773d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccd3e878be4763dd6 : Rule (edge c3164088d1a7bebd2) :=
  labelled_rule c3164088d1a7bebd2 cf7850431cb5a4122 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c508c2fe935a5d4c0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc98c563082822f5c : Rule (edge c1a974eecec36aabc) :=
  labelled_rule c1a974eecec36aabc cdad3fca2dd872f4e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c5e713aeb06f47d7a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c53beaef94f4a6f35 : Rule (edge ca6848d72a62048db) :=
  labelled_rule ca6848d72a62048db cd2cece6add24ec41 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c6fbf9411f75e602c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c08b3bcc07515f4ae : Rule (edge c4dc2242d4ed5925b) :=
  labelled_rule c4dc2242d4ed5925b c3a5a1838733440be c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c96962afb8facb888) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7b9061a75e30c3ae : Universal (edge c5f1d1b975d8d5a16) 20 :=
  by_window ([ca2aa68ffb9d6b5a8, cf478a61ce26eed73] : List (Rule (edge c5f1d1b975d8d5a16))).get 20 0 10 (by decide) (by decide)

def cc5873ba43688aea8 : Rule (edge c225729601ed7c760) :=
  labelled_rule c225729601ed7c760 c39876853bab3c715 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cc4bb58314651fbcc) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c20e042317cdc69bc : Rule (edge ccfb21394571e6ccc) :=
  labelled_rule ccfb21394571e6ccc c773400d5fc34b9c0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cb0948a648d319341) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c060b61d0166de6af : Rule (edge ca7164b7eb6d84c41) :=
  labelled_rule ca7164b7eb6d84c41 c1dc45bbdf80087ee c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c73160b3b69702cc0) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c52e12ddd6d948991 : PortOrder.Rule (edge cf3239bdab14e41a6) :=
  PortOrder.labelled cf3239bdab14e41a6 (PortOrder.four 0 5 12 0) (PortOrder.four 0 7 15 0) (PortOrder.four 0 19 15 0)
    (PortOrder.forests c506505ea77394bb5 c5653410f4c615d03 c440360f56f358898 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c5653410f4c615d03 c440360f56f358898 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c003a3b72ec96ef02) (by exact @cccfe4dfe61ef7cf6) (by exact @c7227043c9b76d235))
    c6a24d5034998106b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf3239bdab14e41a6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c5653410f4c615d03 c440360f56f358898 c506505ea77394bb5) p)) (c6a24d5034998106b e.1) (c6a24d5034998106b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ca7639090e079f293 : Rule (edge c18c7ad42125f47b1) :=
  labelled_rule c18c7ad42125f47b1 c424b7c4a104eaff2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c3458b72ebca524a7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c072dfd332fd3d80e : Universal (edge c056fbb07c4032a5f) 18 :=
  LeafCertificates.relabel c056fbb07c4032a5f c2a1b92b0122188a9 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15]).get false (by decide) (by decide) (by exact @c17d3f1d623fd0538) (by decide)

theorem ca5b25b69a354fe67 : Universal (edge c19175f157aa543b5) 19 :=
  LeafCertificates.relabel c19175f157aa543b5 cba13ca10ec862fd8 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get false (by decide) (by decide) (by exact @c5f33fd12c47d6e42) (by decide)

def cf220cdf353d01011 : Rule (edge cd105d2f0d67344b6) :=
  labelled_rule cd105d2f0d67344b6 c1e7c3978d49b1bc9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c54dc7935b959ffc5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c945e51cb72bf6b86 : Rule (edge c86957d7c26c1d509) :=
  labelled_rule c86957d7c26c1d509 c7dfb61e3c10a387e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ca4a0b6d2c2ddb355) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c840604b150ba6d57 : Rule (edge c06e622665a2f0be5) :=
  labelled_rule c06e622665a2f0be5 c333a878e83ea8d96 cb591db05e63ae47b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c79d9765aa15a8430) (by decide) (by decide)

def cc3f5fcc2339cf835 : Rule (edge c4ea05c613a3659b7) :=
  labelled_rule c4ea05c613a3659b7 cd9b8f4b99e61258a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c8e8a251e9d90c037) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c68a852cc051577f2 : Rule (edge c4e560e0c6bf2d824) :=
  labelled_rule c4e560e0c6bf2d824 c14a52ca3747a9760 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c06c6c93a7d961802) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0446c9fe213047cd : Rule (edge c8318aee4427d94f3) :=
  labelled_rule c8318aee4427d94f3 c8bd37a69484a281f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ca60a92320fba0902) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0b2dd4cf60fa11c9 : Rule (edge c84d135e71c42620f) :=
  labelled_rule c84d135e71c42620f c6f0e0cf6e463816b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c2a20e31f520b2cb6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca84a7251a6925404 : Rule (edge c5705003c13e702f1) :=
  labelled_rule c5705003c13e702f1 c949a4b0bc11caca8 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c75cb794c85292ec2) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cd0bb8db9603600e8 : PortOrder.Rule (edge ce25487b55a73e214) :=
  PortOrder.labelled ce25487b55a73e214 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c21c455c79c3bbb20 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c21c455c79c3bbb20 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3d564b62b15804df) (by exact @c7227043c9b76d235))
    c437ac61d8cef7b39 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce25487b55a73e214.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c21c455c79c3bbb20 c506505ea77394bb5) p)) (c437ac61d8cef7b39 e.1) (c437ac61d8cef7b39 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c722f8c7c3c383403 : PortOrder.Rule (edge c8f285f425d9ff47b) :=
  PortOrder.labelled c8f285f425d9ff47b (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c52233607e8685197 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c52233607e8685197 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6321377c712ccc3a) (by exact @c7227043c9b76d235))
    c14759ef8e3133a31 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8f285f425d9ff47b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c52233607e8685197 c506505ea77394bb5) p)) (c14759ef8e3133a31 e.1) (c14759ef8e3133a31 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2369a76ca774d596 : PortOrder.Rule (edge c405b62de582deb08) :=
  PortOrder.labelled c405b62de582deb08 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 20 0) (PortOrder.four 0 20 20 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c252253c11f895f3a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c252253c11f895f3a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c386c4020f6c6db77) (by exact @c7227043c9b76d235))
    c919f5ae8ce88bd8b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c405b62de582deb08.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c252253c11f895f3a c506505ea77394bb5) p)) (c919f5ae8ce88bd8b e.1) (c919f5ae8ce88bd8b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c0b3199e0dd0d7159 : Universal (edge c944608cd1172aaf6) 17 :=
  LeafCertificates.relabel c944608cd1172aaf6 c634c63154f912ddf ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @c12ad1893af42e5c6) (by decide)

theorem c50340773230ae8a5 : Universal (edge c9fcb13c7d3693343) 18 :=
  combine_pieces c9fcb13c7d3693343 cd7f8bf509a7fee42 cc1e2d10e56b2b395 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 7 (by exact @caf1a4720be706aab) (by exact @ca3d6560dfc3017c2) (by decide) (by decide)

theorem ceba3152a350e47a0 : Universal (edge cc3d0ffd993e06ef4) 18 :=
  LeafCertificates.relabel cc3d0ffd993e06ef4 c1dd0aae2ca831845 ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15]).get true (by decide) (by decide) (by exact @c102284116d9ba273) (by decide)

theorem cb232151f6d2ce0ec : Universal (edge c6031979828048c3d) 19 :=
  combine_pieces c6031979828048c3d cd7f8bf509a7fee42 c04eae945e7341ca4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 9 (by exact @caf1a4720be706aab) (by exact @ce139e66214446db1) (by decide) (by decide)

theorem c454587355352683f : Universal (edge c3ba80ef199c5e35b) 19 :=
  LeafCertificates.relabel c3ba80ef199c5e35b c2146322074d414db ([0, 11, 10, 12, 13, 14, 7, 6, 8, 9, 1, 2, 3, 4, 5, 15, 16]).get true (by decide) (by decide) (by exact @cf2fdd10485cdab7b) (by decide)

theorem cdb69ad2bc8bf027c : Universal (edge c708a9566c6774d02) 21 :=
  combine_pieces c708a9566c6774d02 cd7f8bf509a7fee42 c34c77c07615c167f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    18 11 (by exact @caf1a4720be706aab) (by exact @c447d511931adee0e) (by decide) (by decide)

noncomputable def cf938462a4f8917f9 : PortOrder.Rule (edge c786ab577b7892d7b) :=
  PortOrder.labelled c786ab577b7892d7b (PortOrder.four 0 14 3 0) (PortOrder.four 0 17 3 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests c506505ea77394bb5 c8dcd9d85f7e8e6e3 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8dcd9d85f7e8e6e3 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd92f6084798e7791) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    cd9f5c29596103783 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c786ab577b7892d7b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8dcd9d85f7e8e6e3 c333a878e83ea8d96 c506505ea77394bb5) p)) (cd9f5c29596103783 e.1) (cd9f5c29596103783 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c1d437d852c12d59e : Rule (edge caad6edc805972b47) :=
  labelled_rule caad6edc805972b47 c506505ea77394bb5 cadda4da020d6e4fb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ccea2e1455c252a42) (by decide) (by decide)

theorem c9b2618bcaba326df : Universal (edge c72c8905df6455fc2) 19 :=
  combine_pieces c72c8905df6455fc2 cd7f8bf509a7fee42 ce75d81ef3b194f21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 9 (by exact @caf1a4720be706aab) (by exact @c21a15633ecf9bde6) (by decide) (by decide)

def cec8804a072a4aca4 : Rule (edge ce5573e9b1f6f94d0) :=
  labelled_rule ce5573e9b1f6f94d0 c506505ea77394bb5 c2cc087de2cdf1e23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cd958bf4461776927) (by decide) (by decide)

theorem cc47096905d91caef : Universal (edge c950286ea5b50f394) 21 :=
  combine_pieces c950286ea5b50f394 cd7f8bf509a7fee42 c76b95ea9798f1d77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    18 11 (by exact @caf1a4720be706aab) (by exact @caf504c8456b2e142) (by decide) (by decide)

noncomputable def cd7e63da02486bc5a : PortOrder.Rule (edge cbd17c986f691cef1) :=
  PortOrder.labelled cbd17c986f691cef1 (PortOrder.four 0 14 3 0) (PortOrder.four 0 17 3 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests c506505ea77394bb5 c2afe9e47615bbf9d c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c2afe9e47615bbf9d c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c83bcf26c54e0237c) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    cd9f5c29596103783 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbd17c986f691cef1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c2afe9e47615bbf9d c333a878e83ea8d96 c506505ea77394bb5) p)) (cd9f5c29596103783 e.1) (cd9f5c29596103783 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd6a08d9535ccf478 : Universal (edge cb7c1f1692d518c8f) 25 :=
  combine_pieces cb7c1f1692d518c8f cd7f8bf509a7fee42 c0fe28246241df624 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @caf1a4720be706aab) (by exact @ccf5d0236a83f1637) (by decide) (by decide)

def c642670ae48b2923d : Rule (edge c922ed9acd3a37a6a) :=
  labelled_rule c922ed9acd3a37a6a c506505ea77394bb5 cbfce3a05df5a69d3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c02101c732d6e904e) (by decide) (by decide)

theorem c51f055e7dc076dc5 : Universal (edge cb04588e88851ba99) 21 :=
  combine_pieces cb04588e88851ba99 cd7f8bf509a7fee42 c8751ee0c1ef07142 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    18 11 (by exact @caf1a4720be706aab) (by exact @c88f2e7a342921fa6) (by decide) (by decide)

theorem ccd4f5b6384c9207e : Universal (edge c0f15ceead52ed383) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0f15ceead52ed383))).get ([c4a37ed35f1eec95a] : List (PortOrder.Rule (edge c0f15ceead52ed383))).get 36 18 (by decide) (by decide) (by decide)

theorem c6570521348046bc6 : Universal (edge ce5def412b7628f76) 25 :=
  combine_pieces ce5def412b7628f76 cd7f8bf509a7fee42 c563b7edbeec68fe2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @caf1a4720be706aab) (by exact @c11b5826010ceabb2) (by decide) (by decide)

def c6464f205e4044460 : Rule (edge c1c40d6ea5a7fc4c2) :=
  labelled_rule c1c40d6ea5a7fc4c2 c506505ea77394bb5 c42f35a7b7d2542fb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c55523743609c010c) (by decide) (by decide)

theorem c6c29a0facb5ac3d1 : Universal (edge ccbc70f940fcd3aea) 18 :=
  ScoreSeed.by_scores ([c902a5e9315f7c034, c5ea34e72d96f53d0] : List (Rule (edge ccbc70f940fcd3aea))).get 18 8 10 (by decide) cd47810c36b74dafa

theorem c17afafd4a274caa9 : Universal (edge c7f9379f26f4f3ceb) 18 :=
  combine_pieces c7f9379f26f4f3ceb c9285e3d6ea34c4c5 ce9a9fe1773e586bb ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4]).get
    18 8 (by exact @ccd2eec1eb37d3226) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

theorem c4447bd452cd50923 : Universal (edge c72b9b34a3ae97d21) 12 :=
  combine_pieces c72b9b34a3ae97d21 c044852ccd1fb52ab c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    12 2 (by exact @cd4f70616cb9972b6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c722706f7ac5f1f50 : Rule (edge c99c05e9b956d61de) :=
  labelled_rule c99c05e9b956d61de c4b0370644c9297ca c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3)]).get
    11 4 (by exact @cf39cb4696cff1214) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c15501e73ff928197 : Universal (edge c41dfc204a4519902) 20 :=
  combine_pieces c41dfc204a4519902 c9285e3d6ea34c4c5 c21d6b4b6e2e72874 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4, .inr 5]).get
    18 10 (by exact @ccd2eec1eb37d3226) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

def ca3be6cbb1305b97b : Rule (edge cc5c7dd3f4db24012) :=
  labelled_rule cc5c7dd3f4db24012 cf7c7848b442b5292 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c0f49dec3e65318d3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf32fa74f8b07efe6 : Rule (edge cc5c7dd3f4db24012) :=
  labelled_rule cc5c7dd3f4db24012 c4b0370644c9297ca c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    11 6 (by exact @cf39cb4696cff1214) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

noncomputable def cee7c1e2fe4cae2db : PortOrder.Rule (edge c6c34c413154117fd) :=
  PortOrder.labelled c6c34c413154117fd (PortOrder.four 1 10 0 7) (PortOrder.four 1 18 0 7) (PortOrder.four 18 18 0 17)
    (PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c506505ea77394bb5 c8fc51f7eb37c7936) (PortOrder.four_bounds c4781a4657d72e7b6 c9285e3d6ea34c4c5 c506505ea77394bb5 c8fc51f7eb37c7936 (by exact @cd06fbaed28e3fe49) (by exact @ccd2eec1eb37d3226) (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0))
    c2f7ebdc819b4bcb0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6c34c413154117fd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c506505ea77394bb5 c8fc51f7eb37c7936) p)) (c2f7ebdc819b4bcb0 e.1) (c2f7ebdc819b4bcb0 e.2)))=true by decide) e he))
    [(false,true), (true,false), (true,true), (false,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceba5a224670d4b0f : PortOrder.Rule (edge c93c54d46b2f9fd46) :=
  PortOrder.labelled c93c54d46b2f9fd46 (PortOrder.four 1 10 0 8) (PortOrder.four 1 18 0 8) (PortOrder.four 19 18 0 18)
    (PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c506505ea77394bb5 c0ac2352b3caf5ecb) (PortOrder.four_bounds c4781a4657d72e7b6 c9285e3d6ea34c4c5 c506505ea77394bb5 c0ac2352b3caf5ecb (by exact @cd06fbaed28e3fe49) (by exact @ccd2eec1eb37d3226) (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b))
    cfddfbee0c174ff7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c93c54d46b2f9fd46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c506505ea77394bb5 c0ac2352b3caf5ecb) p)) (cfddfbee0c174ff7f e.1) (cfddfbee0c174ff7f e.2)))=true by decide) e he))
    [(false,true), (true,false), (true,true), (false,false)] (by decide) (by decide) (by decide) (by decide)

theorem c3fc7f9e805f42713 : Universal (edge cdb339c0fd3f78dd6) 18 :=
  combine_pieces cdb339c0fd3f78dd6 cae44a7f27cdab4cf ce101af2fbc595c82 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ca6fc69eb2a5240a9) (by exact @c82b2f6bcd6f05b1e) (by decide) (by decide)

theorem ccedda6a74ce881f0 : Universal (edge c1e88070dafa6116c) 18 :=
  combine_pieces c1e88070dafa6116c c9285e3d6ea34c4c5 c51a0a3267058d98f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4]).get
    18 7 (by exact @ccd2eec1eb37d3226) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem c1fa8ea5b78c1ed71 : Universal (edge c86ed71649956d120) 11 :=
  combine_pieces c86ed71649956d120 c4b0370644c9297ca c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @cf39cb4696cff1214) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c3260ea8573a1e905 : Universal (edge c2872242c7ebe6aed) 19 :=
  combine_pieces c2872242c7ebe6aed c9285e3d6ea34c4c5 cb369f3a5b060e1a2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4, .inr 5]).get
    18 9 (by exact @ccd2eec1eb37d3226) (by exact @c4728d7666d542efb) (by decide) (by decide)

theorem c6cc70cfbf8862d34 : Universal (edge c397b3eac15589d6f) 21 :=
  combine_pieces c397b3eac15589d6f c9285e3d6ea34c4c5 ca75e1665b73ff26a ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4, .inr 5, .inr 6]).get
    18 11 (by exact @ccd2eec1eb37d3226) (by exact @c57f955a9a1a3c529) (by decide) (by decide)

noncomputable def c680eb576b03073eb : PortOrder.Rule (edge c608b6df605cb3aa6) :=
  PortOrder.labelled c608b6df605cb3aa6 (PortOrder.four 1 10 1 7) (PortOrder.four 1 18 1 7) (PortOrder.four 18 18 19 17)
    (PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c4781a4657d72e7b6 c8fc51f7eb37c7936) (PortOrder.four_bounds c4781a4657d72e7b6 c9285e3d6ea34c4c5 c4781a4657d72e7b6 c8fc51f7eb37c7936 (by exact @cd06fbaed28e3fe49) (by exact @ccd2eec1eb37d3226) (by exact @cd06fbaed28e3fe49) (by exact @c9a42a21c55c730d0))
    c188504a794ccd5fa (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c608b6df605cb3aa6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c4781a4657d72e7b6 c8fc51f7eb37c7936) p)) (c188504a794ccd5fa e.1) (c188504a794ccd5fa e.2)))=true by decide) e he))
    [(false,true), (true,true), (false,false), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c27f18348c4b0f006 : PortOrder.Rule (edge c608b6df605cb3aa6) :=
  PortOrder.labelled c608b6df605cb3aa6 (PortOrder.four 1 10 1 7) (PortOrder.four 1 18 1 7) (PortOrder.four 11 18 12 19)
    (PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c4781a4657d72e7b6 c8fc51f7eb37c7936) (PortOrder.four_bounds c4781a4657d72e7b6 c9285e3d6ea34c4c5 c4781a4657d72e7b6 c8fc51f7eb37c7936 (by exact @cd06fbaed28e3fe49) (by exact @ccd2eec1eb37d3226) (by exact @cd06fbaed28e3fe49) (by exact @c9a42a21c55c730d0))
    c188504a794ccd5fa (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c608b6df605cb3aa6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c9285e3d6ea34c4c5 c4781a4657d72e7b6 c8fc51f7eb37c7936) p)) (c188504a794ccd5fa e.1) (c188504a794ccd5fa e.2)))=true by decide) e he))
    [(false,true), (false,false), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c18f0fc1a96806750 : Universal (edge c1c5ed17566551535) 19 :=
  combine_pieces c1c5ed17566551535 c9285e3d6ea34c4c5 c5f1db9820fb76545 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4, .inr 5]).get
    18 9 (by exact @ccd2eec1eb37d3226) (by exact @cc0ac9e29f03ff766) (by decide) (by decide)

def c014df603cab7244e : Rule (edge c799d8e9e856c78c3) :=
  labelled_rule c799d8e9e856c78c3 c4781a4657d72e7b6 c02f0788062376cfd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c161e319cecc04683) (by decide) (by decide)

theorem cc1e3f144c848cce6 : Universal (edge cc679e523a5f81fb3) 11 :=
  combine_pieces cc679e523a5f81fb3 c4b0370644c9297ca c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @cf39cb4696cff1214) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c8377a46bf149415b : Rule (edge c480d0c1d007d91d5) :=
  labelled_rule c480d0c1d007d91d5 cf10690acbf708a6f c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3)]).get
    10 4 (by exact @c99094e579e677757) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c796c2261561addc8 : Universal (edge c1f2c1115057fd48c) 17 :=
  LeafCertificates.relabel c1f2c1115057fd48c c3ee4f0a90ec480f6 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c410feed88e155822) (by decide)

theorem c840eade1e21e44b9 : Universal (edge c3cdf1256f769dc1e) 15 :=
  LeafCertificates.relabel c3cdf1256f769dc1e c215c22f04a64d017 ([1, 2, 3, 4, 5, 0, 6, 7, 8]).get true (by decide) (by decide) (by exact @ca8b08a2e05be6a5a) (by decide)

theorem c576e054b4eeed154 : Universal (edge cdf3b8e2cbfdc73a1) 11 :=
  combine_pieces cdf3b8e2cbfdc73a1 c4b0370644c9297ca c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @cf39cb4696cff1214) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cd353da34f57eda3e : Universal (edge cf9e694c17eb9d333) 15 :=
  LeafCertificates.relabel cf9e694c17eb9d333 c5a3499e888d95d33 ([3, 6, 7, 8, 9, 2, 1, 0, 4, 5, 10, 11]).get true (by decide) (by decide) (by exact @c763d11eae193e62f) (by decide)

def c5225a1629eb7788a : Rule (edge ce42b50fba9edf8a4) :=
  labelled_rule ce42b50fba9edf8a4 c2ab916ff4d68a2fc c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c467c238a9460fdca) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8c2997ec69879a2e : Rule (edge c23c26e447ae3a9fb) :=
  labelled_rule c23c26e447ae3a9fb c506505ea77394bb5 c31e93160f9453beb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c4c6097407dd9b2a7) (by decide) (by decide)

theorem cf7cdf67b292a6e0a : Universal (edge c79e88e5ddc9586d8) 9 :=
  LeafCertificates.relabel c79e88e5ddc9586d8 cc865e2e7424f72ed ([1, 2, 3, 0, 4, 5, 6]).get true (by decide) (by decide) (by exact @c3ff1286aaa39eb67) (by decide)

theorem c752caf55d6fa4446 : Universal (edge c24328592dddf3a17) 24 := by
  intro V _ R law room; exact single c69c3b3ed47a5517c R law (by change 24≤_; omega)

theorem c2984bf550545157d : Universal (edge c48fb201542e99a12) 26 := by
  intro V _ R law room; exact single cdc259801c08e2393 R law (by change 26≤_; omega)

theorem c2441f6948b226986 : Universal (edge cf9bd04bf4d18aec9) 16 :=
  by_window ([ca05863d2a52eda66, c1231396a9a04a1ab, c9230cc862e70b9b9] : List (Rule (edge cf9bd04bf4d18aec9))).get 16 8 0 (by decide) (by decide)

def c91b0149bc32870cf : Rule (edge cd99b7cc57982d1c7) :=
  labelled_rule cd99b7cc57982d1c7 c506505ea77394bb5 c2404db92e640ffbb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c025d1bc6d8805390) (by decide) (by decide)

theorem c1b974f75c5294c48 : Universal (edge c19ba50e53e0d6502) 14 :=
  by_window ([c2bb74ac168c5895f] : List (Rule (edge c19ba50e53e0d6502))).get 14 0 7 (by decide) (by decide)

theorem cc1c1b5cee8ff769d : Universal (edge c02359942a7a872c6) 20 :=
  combine_pieces c02359942a7a872c6 c315fd6bd0c94539e c6b1cd4ace2d27a7f ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 11 (by exact @c4ddb98f48358c9f5) (by exact @c16fbc3e4c67d8a26) (by decide) (by decide)

theorem c39184ffe2b5d63f4 : Universal (edge cfb1a74494f0b9e09) 24 :=
  by_window ([c2a8e4ae5b2162166] : List (Rule (edge cfb1a74494f0b9e09))).get 24 0 12 (by decide) (by decide)

theorem ccab9ec5338abdf07 : Universal (edge cc6ea79c9a9f521f0) 18 :=
  by_window ([c0e5b34dd3e63305d] : List (Rule (edge cc6ea79c9a9f521f0))).get 18 0 9 (by decide) (by decide)

theorem cf31a4317ec8dc5b7 : Universal (edge c94c48b07caff59dc) 28 :=
  by_window ([c00c9ea965fca5cd7] : List (Rule (edge c94c48b07caff59dc))).get 28 0 14 (by decide) (by decide)

theorem c4e1b52536cf617c9 : Universal (edge c22912e3eb475fc71) 17 :=
  combine_pieces c22912e3eb475fc71 cae44a7f27cdab4cf c98eee2414847b5af ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @ca6fc69eb2a5240a9) (by exact @c4db0fdec72029441) (by decide) (by decide)

def c8b825f35e6d6a787 : Rule (edge cf46b7c17c8303269) :=
  labelled_rule cf46b7c17c8303269 c98eee2414847b5af c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c4db0fdec72029441) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8f3b4149f69e2b9c : Universal (edge cea9db716cf6b574e) 9 :=
  LeafCertificates.relabel cea9db716cf6b574e cc865e2e7424f72ed ([1, 2, 3, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @c3ff1286aaa39eb67) (by decide)

def c928df9815f77970f : Rule (edge c39df74e0fe85f246) :=
  labelled_rule c39df74e0fe85f246 c7712e94a87472261 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c891f5fa23daf3e6a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c197389142e029177 : Rule (edge c76d190413aca9a2b) :=
  labelled_rule c76d190413aca9a2b c653c1f334e88b27c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c9afc777de001581a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb8058452e3035db5 : Rule (edge c1cc88ec601289579) :=
  labelled_rule c1cc88ec601289579 cb363d40803c86fcd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c6b88bbcb48fa38d9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4219a6b5c6ba9a0b : Universal (edge cf2c4cc467cb0b74c) 18 :=
  combine_pieces cf2c4cc467cb0b74c cae44a7f27cdab4cf c6ca2284e24463328 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ca6fc69eb2a5240a9) (by exact @c2fe5ce4735e43811) (by decide) (by decide)

def cdeb27d58921056e9 : Rule (edge c8c249bc23dba19d9) :=
  labelled_rule c8c249bc23dba19d9 c6ca2284e24463328 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c2fe5ce4735e43811) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc365f1f46cf4e1e2 : Rule (edge c62691fb7cfff4c09) :=
  labelled_rule c62691fb7cfff4c09 c8448063aad6a3499 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c9cb416c05ffb640a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c08487124d700171a : Rule (edge c63bba2ab24c27fa2) :=
  labelled_rule c63bba2ab24c27fa2 c03711b40bcc50297 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c7ed68eb9d7fc436d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb4735b2001a26668 : Rule (edge c35aec2e1c70c2b6b) :=
  labelled_rule c35aec2e1c70c2b6b cc5081f8d1d1a5f8d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c50a25604e620167a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7c25219e1f7ed33e : Rule (edge cb7c7085483a8326a) :=
  labelled_rule cb7c7085483a8326a cbc3683f714ee68e5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c6dcc4ae9dc59ba50) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd431b85381161291 : Rule (edge c051198d31f39f185) :=
  labelled_rule c051198d31f39f185 c506505ea77394bb5 ce24418fe3dd8e8c2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c7869f058c28d9fe3) (by decide) (by decide)

def c4f2275c47b8c478b : Rule (edge c051198d31f39f185) :=
  labelled_rule c051198d31f39f185 c2760c4fdf079f49d c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @cef477b5722de0122) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cff2692dfe787d97d : Rule (edge c8dbcdb4297f1d1e6) :=
  labelled_rule c8dbcdb4297f1d1e6 c506505ea77394bb5 c75d238a51a406b00 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cc4981e7bf4bbc449) (by decide) (by decide)

def c61d7ca855272e446 : Rule (edge ce0f4a88799091d83) :=
  labelled_rule ce0f4a88799091d83 c506505ea77394bb5 ca7db2b8c840dd062 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c396016e9f16d9b79) (by decide) (by decide)

noncomputable def cb225bead1b9df9ca : PortOrder.Rule (edge c20a10f45453bad03) :=
  PortOrder.labelled c20a10f45453bad03 (PortOrder.four 0 10 3 0) (PortOrder.four 0 12 3 0) (PortOrder.four 0 12 13 0)
    (PortOrder.forests c506505ea77394bb5 c22b378f948f4943e c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c22b378f948f4943e c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd0cdd3f970a19706) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c7ba39c0fd01cd497 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c20a10f45453bad03.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c22b378f948f4943e c333a878e83ea8d96 c506505ea77394bb5) p)) (c7ba39c0fd01cd497 e.1) (c7ba39c0fd01cd497 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c75f3ac5cb958dc38 : Universal (edge c5a6ed46865c19d75) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5a6ed46865c19d75))).get ([ca1fa44455e2ea8ab] : List (PortOrder.Rule (edge c5a6ed46865c19d75))).get 30 15 (by decide) (by decide) (by decide)

theorem c06e043939e17d458 : Universal (edge ca07930b790cdfca8) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca07930b790cdfca8))).get ([cf40e975dbad512d7] : List (PortOrder.Rule (edge ca07930b790cdfca8))).get 32 16 (by decide) (by decide) (by decide)

theorem c51f5361289bea207 : Universal (edge c79e9d7b82c1eb48a) 17 :=
  combine_pieces c79e9d7b82c1eb48a c315fd6bd0c94539e ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c4ddb98f48358c9f5) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c9faa635c30fe4dcc : Universal (edge c4d11c497a41109f6) 28 :=
  by_window ([cba0d7ffa32adf79f] : List (Rule (edge c4d11c497a41109f6))).get 28 0 14 (by decide) (by decide)

noncomputable def c15715108429a880d : PortOrder.Rule (edge ce5982be96e9f02e4) :=
  PortOrder.labelled ce5982be96e9f02e4 (PortOrder.four 0 8 10 1) (PortOrder.four 0 8 18 1) (PortOrder.four 0 19 18 11)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd7f8bf509a7fee42 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cd7f8bf509a7fee42 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @caf1a4720be706aab) (by exact @cd06fbaed28e3fe49))
    c1ea7a304b7d7aca5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce5982be96e9f02e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd7f8bf509a7fee42 c4781a4657d72e7b6) p)) (c1ea7a304b7d7aca5 e.1) (c1ea7a304b7d7aca5 e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

def c97f1fe9c61420f52 : Rule (edge c3d23cf66df92ad67) :=
  labelled_rule c3d23cf66df92ad67 cb4604c26bdfb5b06 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c094d8decb21b99bd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c37da8b26e305f9d3 : Universal (edge c2bef29ead2d233fe) 18 :=
  LeafCertificates.relabel c2bef29ead2d233fe cd7f8bf509a7fee42 ([1, 0, 6, 7, 8, 9, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @caf1a4720be706aab) (by decide)

def c93b8394a62fb25f5 : Rule (edge c9ae237a00434e3ce) :=
  labelled_rule c9ae237a00434e3ce cf39e366b6a3c89c7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ce3ffe4f26608665b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb351f725240a8d5c : Universal (edge c50cbaffc0c293e07) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c50cbaffc0c293e07))).get ([c1d81a706b76b66b0] : List (PortOrder.Rule (edge c50cbaffc0c293e07))).get 36 18 (by decide) (by decide) (by decide)

def c953f239f2ad85058 : Rule (edge c897fe11705762e49) :=
  labelled_rule c897fe11705762e49 cf280f32d619c491e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c6de24e48894acb03) (by exact @c7227043c9b76d235) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x04
import Sumner_SingleLayer03x05
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x05
import Sumner_SingleLayer04x06
import Sumner_SingleLayer04x07
import Sumner_SingleLayer04x08

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem cfa9a6f42bdcb1982 : Universal (edge c0ef60c96a8d89a5b) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0ef60c96a8d89a5b))).get ([c13b9beb87bffdd68] : List (PortOrder.Rule (edge c0ef60c96a8d89a5b))).get 32 16 (by decide) (by decide) (by decide)

theorem cca63c3a010be9091 : Universal (edge c3409b14c308da789) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3409b14c308da789))).get ([ceebc8bd715718c30] : List (PortOrder.Rule (edge c3409b14c308da789))).get 34 17 (by decide) (by decide) (by decide)

theorem c6e4661a6d983709f : Universal (edge cc675256f254b3068) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc675256f254b3068))).get ([c431077aa9f9326e0] : List (PortOrder.Rule (edge cc675256f254b3068))).get 36 18 (by decide) (by decide) (by decide)

theorem c658f8a6d98f84eb0 : Universal (edge c55f0dae3417376b4) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c55f0dae3417376b4))).get ([c909195aaa0bb27e9] : List (PortOrder.Rule (edge c55f0dae3417376b4))).get 38 19 (by decide) (by decide) (by decide)

theorem cc73b3f7b81d073b7 : Universal (edge c7fd229d586fe89d9) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7fd229d586fe89d9))).get ([c40200ffd1dfa0bb7] : List (PortOrder.Rule (edge c7fd229d586fe89d9))).get 40 20 (by decide) (by decide) (by decide)

theorem cdf8ca64ff0b6efbc : Universal (edge c16b5a1cefed35603) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c16b5a1cefed35603))).get ([cf5ed40f1dc0062e7] : List (PortOrder.Rule (edge c16b5a1cefed35603))).get 42 21 (by decide) (by decide) (by decide)

theorem cd24087807d7ae5db : Universal (edge c68d329514013e093) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c68d329514013e093))).get ([cb5055d4b682f3557, cfc6856f510234a9d] : List (PortOrder.Rule (edge c68d329514013e093))).get 29 14 (by decide) (by decide) (by decide)

theorem c77ed4f15f1500103 : Universal (edge c2369012c74a2687c) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2369012c74a2687c))).get ([c4c5a0675e4f8d580, c0154e55d6490f7a4] : List (PortOrder.Rule (edge c2369012c74a2687c))).get 31 15 (by decide) (by decide) (by decide)

theorem c03a5911ddf770f5e : Universal (edge c0fa10166b4756d80) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0fa10166b4756d80))).get ([c4a63fb369f28d173, cc3d2ed5fb0d2253c] : List (PortOrder.Rule (edge c0fa10166b4756d80))).get 33 16 (by decide) (by decide) (by decide)

theorem c83016a8e420177e8 : Universal (edge c8aff90cb9561b12a) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8aff90cb9561b12a))).get ([cc3c4e35d716efae1, c7f2d4451141f427a] : List (PortOrder.Rule (edge c8aff90cb9561b12a))).get 35 17 (by decide) (by decide) (by decide)

theorem ce710dc43c0944c6d : Universal (edge c7e6f6fa0781e64f7) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7e6f6fa0781e64f7))).get ([c2c0736bc13f3e7e4, ca7a7d1d5bef72040] : List (PortOrder.Rule (edge c7e6f6fa0781e64f7))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c03fb978ec5f3d0fa : PortOrder.Rule (edge cd439f3a7961c5219) :=
  PortOrder.labelled cd439f3a7961c5219 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c84d16a943d1b49b3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c84d16a943d1b49b3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0c2e13f77dd87a27) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd439f3a7961c5219.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c84d16a943d1b49b3 c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb368a31374855177 : Universal (edge c3fac20cd2857da25) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3fac20cd2857da25))).get ([cf884fd646ccac3d3, cdceff1e09ff49d76] : List (PortOrder.Rule (edge c3fac20cd2857da25))).get 31 15 (by decide) (by decide) (by decide)

theorem c5ec0213a87ea0e3a : Universal (edge c9001163b65554bcd) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9001163b65554bcd))).get ([c2d50666ba5b062ee, c20895f7139a6322a] : List (PortOrder.Rule (edge c9001163b65554bcd))).get 33 16 (by decide) (by decide) (by decide)

theorem c46a72d73c574ce71 : Universal (edge c996b63a83f7b5bd8) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c996b63a83f7b5bd8))).get ([c1a0159a6df83c650, cd3ab5534fad7fcfc] : List (PortOrder.Rule (edge c996b63a83f7b5bd8))).get 35 17 (by decide) (by decide) (by decide)

theorem cfee9fdc7c33d0c47 : Universal (edge c7f93f00cedcd28b7) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7f93f00cedcd28b7))).get ([c32357c4e852d2cec, cefd106410ce967c4] : List (PortOrder.Rule (edge c7f93f00cedcd28b7))).get 37 18 (by decide) (by decide) (by decide)

theorem c46d900b3eaae8d12 : Universal (edge ca56a0288a197816e) 17 :=
  LeafCertificates.relabel ca56a0288a197816e ced58d5cad9915b76 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c9787fc7b93e6a0b6) (by decide)

theorem c8c5c1eae74d57b7f : Universal (edge c3e937d917ac043d6) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3e937d917ac043d6))).get ([cfaa1fcb5231828a2, c0371851df258cbd0] : List (PortOrder.Rule (edge c3e937d917ac043d6))).get 33 16 (by decide) (by decide) (by decide)

theorem c493566f311850c70 : Universal (edge cf180eb7177dc20cb) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf180eb7177dc20cb))).get ([c821ae8235ff0158d, cf609f664e76c76eb] : List (PortOrder.Rule (edge cf180eb7177dc20cb))).get 35 17 (by decide) (by decide) (by decide)

theorem ceb6725b9cc09a79f : Universal (edge c7b84f2e014d6f55d) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7b84f2e014d6f55d))).get ([c21b9e67bea513eed, cf43eff2df8f71b9b] : List (PortOrder.Rule (edge c7b84f2e014d6f55d))).get 37 18 (by decide) (by decide) (by decide)

theorem cf3ac5487fd257c31 : Universal (edge cb369e11fd8a0f5a8) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb369e11fd8a0f5a8))).get ([c45a8500875a5ad03, c4ad644c6313475ca] : List (PortOrder.Rule (edge cb369e11fd8a0f5a8))).get 35 17 (by decide) (by decide) (by decide)

def c8cfac580d6f8e0bb : Rule (edge cce8cfb9e2c3ceaea) :=
  labelled_rule cce8cfb9e2c3ceaea c506505ea77394bb5 c3b7b727d7cd829d5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c18275f04bc044a10) (by decide) (by decide)

theorem cebfb2322988153ff : Universal (edge ca9212ec2408238fe) 24 := by
  intro V _ R law room; exact single cc4405fd2972e1f6f R law (by change 24≤_; omega)

theorem c307aec51c6972cb5 : Universal (edge c16d6a54d0dd659f0) 26 := by
  intro V _ R law room; exact single c999072d2598e1c93 R law (by change 26≤_; omega)

theorem c1fc12239bf69b475 : Universal (edge c5c6da2d2ad64a8dc) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5c6da2d2ad64a8dc))).get ([c07e8002ce72254ae] : List (PortOrder.Rule (edge c5c6da2d2ad64a8dc))).get 28 14 (by decide) (by decide) (by decide)

theorem c3b576f055541e7e4 : Universal (edge c3e7350b868ce0530) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3e7350b868ce0530))).get ([c7a6ffbe1007166b5] : List (PortOrder.Rule (edge c3e7350b868ce0530))).get 30 15 (by decide) (by decide) (by decide)

theorem c9b9ed085842447c2 : Universal (edge ca8307cea17aa0d38) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca8307cea17aa0d38))).get ([c32bd464e7331826c] : List (PortOrder.Rule (edge ca8307cea17aa0d38))).get 32 16 (by decide) (by decide) (by decide)

theorem cc597897d67ca6e26 : Universal (edge c9fd8e17ee1379de7) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9fd8e17ee1379de7))).get ([c90267d13eb8867bb] : List (PortOrder.Rule (edge c9fd8e17ee1379de7))).get 34 17 (by decide) (by decide) (by decide)

theorem c2ead62a52ac1ecb1 : Universal (edge c4402bd36af7b8602) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4402bd36af7b8602))).get ([cb6125f89369bcbf2] : List (PortOrder.Rule (edge c4402bd36af7b8602))).get 36 18 (by decide) (by decide) (by decide)

theorem c79f7ad138c420abe : Universal (edge c8dd9a8638da9f3f5) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8dd9a8638da9f3f5))).get ([c1cd12152034349a1] : List (PortOrder.Rule (edge c8dd9a8638da9f3f5))).get 38 19 (by decide) (by decide) (by decide)

theorem cbc8cb75778bac99c : Universal (edge c0d28f1e893401cdf) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0d28f1e893401cdf))).get ([cbc3f86421eeaab8b] : List (PortOrder.Rule (edge c0d28f1e893401cdf))).get 40 20 (by decide) (by decide) (by decide)

theorem c74bb8a4a0f3a5368 : Universal (edge ce8be5f7fffb06ba2) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce8be5f7fffb06ba2))).get ([c805d539fcabdb670, c03486b549432476a] : List (PortOrder.Rule (edge ce8be5f7fffb06ba2))).get 29 14 (by decide) (by decide) (by decide)

theorem cea07224b7c2e33dd : Universal (edge ca2110e15886cda13) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca2110e15886cda13))).get ([c9d6c529874161ce7, c6ad638b861d4ba32] : List (PortOrder.Rule (edge ca2110e15886cda13))).get 31 15 (by decide) (by decide) (by decide)

theorem ce212028d91ce6ccf : Universal (edge c527c793984c9d777) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c527c793984c9d777))).get ([c6a197d7c2bbcb8c7, cee19306a9ef1cae5] : List (PortOrder.Rule (edge c527c793984c9d777))).get 33 16 (by decide) (by decide) (by decide)

theorem cc80b9eea286b5739 : Universal (edge c28025ac1b659dcc3) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c28025ac1b659dcc3))).get ([c64f483c1b1857665, c710ae167ff409727] : List (PortOrder.Rule (edge c28025ac1b659dcc3))).get 35 17 (by decide) (by decide) (by decide)

theorem c2be9fcb5cb84f86c : Universal (edge c26f5f9027a40fe23) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c26f5f9027a40fe23))).get ([c7fe9d00dd0db57af, ce6285bdfe160d624] : List (PortOrder.Rule (edge c26f5f9027a40fe23))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c25154ccdf716ad2e : PortOrder.Rule (edge c5cb93853a4ca0c11) :=
  PortOrder.labelled c5cb93853a4ca0c11 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0795868c7762a7da c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c0795868c7762a7da c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c71d6e09d85425a8a) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5cb93853a4ca0c11.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0795868c7762a7da c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd3211d12df6e0a96 : Universal (edge c3c5ea9550dbf23f4) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3c5ea9550dbf23f4))).get ([c8d422635c8d03711, ced9ab245f7374464] : List (PortOrder.Rule (edge c3c5ea9550dbf23f4))).get 31 15 (by decide) (by decide) (by decide)

theorem c8076366bdf55a3da : Universal (edge cac8d3a0c532c50e0) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cac8d3a0c532c50e0))).get ([c2f782276872830d1, c2e1db311fc5f71fb] : List (PortOrder.Rule (edge cac8d3a0c532c50e0))).get 33 16 (by decide) (by decide) (by decide)

theorem c1ee006603c54c6a8 : Universal (edge c111265d0030e61ba) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c111265d0030e61ba))).get ([cd2cb4fb540dc853e, cdd1baa7607cb10f1] : List (PortOrder.Rule (edge c111265d0030e61ba))).get 35 17 (by decide) (by decide) (by decide)

theorem cdb653f6157d1b555 : Universal (edge c1d6bc48f76a5b242) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1d6bc48f76a5b242))).get ([ca1df8421f4b937ba, c258efd2212af6a39] : List (PortOrder.Rule (edge c1d6bc48f76a5b242))).get 37 18 (by decide) (by decide) (by decide)

theorem c3a788645486d8f24 : Universal (edge c8e12e1415114bdf2) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8e12e1415114bdf2))).get ([c8af2ada0ffbe54ac, c749b843aa9acdf76] : List (PortOrder.Rule (edge c8e12e1415114bdf2))).get 33 16 (by decide) (by decide) (by decide)

theorem c01450d8cca6dab18 : Universal (edge c8488e82867282068) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8488e82867282068))).get ([c87681f3d844c0de4, c6d197d6c4ca45f70] : List (PortOrder.Rule (edge c8488e82867282068))).get 35 17 (by decide) (by decide) (by decide)

def c266b5016ce57f205 : Rule (edge c4d4e49288a009e13) :=
  labelled_rule c4d4e49288a009e13 c506505ea77394bb5 c548fd1557568ee81 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c28ffc400cb6ecb5f) (by decide) (by decide)

theorem c2c0e25ce80b52fe1 : Universal (edge c55a8ac3e0118c94b) 24 := by
  intro V _ R law room; exact single c4e1db65d4164fd30 R law (by change 24≤_; omega)

theorem c0cd20fa91f0babe7 : Universal (edge cc21350d98631b6bc) 26 := by
  intro V _ R law room; exact single c3c86a3ab4ff82968 R law (by change 26≤_; omega)

theorem cc2d357cb035abcf1 : Universal (edge c82d78c6da91e6013) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c82d78c6da91e6013))).get ([c10fda0aa76f22a6b] : List (PortOrder.Rule (edge c82d78c6da91e6013))).get 28 14 (by decide) (by decide) (by decide)

theorem c82b8f3366a415b4e : Universal (edge c255f4643803f005e) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c255f4643803f005e))).get ([c66ccada0c149400e] : List (PortOrder.Rule (edge c255f4643803f005e))).get 32 16 (by decide) (by decide) (by decide)

theorem cd3c732d24d14bc29 : Universal (edge c3ed0f59bfbdcde6b) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3ed0f59bfbdcde6b))).get ([c92217ca3a16f06f3] : List (PortOrder.Rule (edge c3ed0f59bfbdcde6b))).get 34 17 (by decide) (by decide) (by decide)

theorem c6a2e8b1abfe8c8c6 : Universal (edge c3fe105d0d3fd89c5) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3fe105d0d3fd89c5))).get ([c8fb9bc02a9251261] : List (PortOrder.Rule (edge c3fe105d0d3fd89c5))).get 36 18 (by decide) (by decide) (by decide)

theorem c4f86e0bb64a86689 : Universal (edge cb7f53e82d9696629) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb7f53e82d9696629))).get ([c6124d8c728e80fa3] : List (PortOrder.Rule (edge cb7f53e82d9696629))).get 38 19 (by decide) (by decide) (by decide)

theorem cc39cd26bce8f8c7d : Universal (edge c9b9657bd11d4544a) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9b9657bd11d4544a))).get ([cd9e3a41944aadb25, cafeed11a719a80d0] : List (PortOrder.Rule (edge c9b9657bd11d4544a))).get 29 14 (by decide) (by decide) (by decide)

theorem c45b97de927953545 : Universal (edge c8bbea5ce06db6323) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8bbea5ce06db6323))).get ([c21ec8c80b771ce3f, c3fdc26ac1cae0530] : List (PortOrder.Rule (edge c8bbea5ce06db6323))).get 31 15 (by decide) (by decide) (by decide)

theorem c79663a94bdfc22e4 : Universal (edge c44cb41554d61ba0d) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c44cb41554d61ba0d))).get ([c54c2a5b2906d3bc2, c4ab0e6c6edf5e01b] : List (PortOrder.Rule (edge c44cb41554d61ba0d))).get 33 16 (by decide) (by decide) (by decide)

theorem c496640d844b831b8 : Universal (edge c84a23b3ecdf35fd4) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c84a23b3ecdf35fd4))).get ([cea832e9280609a62, cbf14ebd0dabbad6f] : List (PortOrder.Rule (edge c84a23b3ecdf35fd4))).get 35 17 (by decide) (by decide) (by decide)

theorem ca230b6800088a4c6 : Universal (edge c79bbf33757502abe) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c79bbf33757502abe))).get ([caaec95962e87de03, cc675551e44c576e8] : List (PortOrder.Rule (edge c79bbf33757502abe))).get 37 18 (by decide) (by decide) (by decide)

theorem c36e995fcc233fbc7 : Universal (edge c717c69bd2a87f4c3) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c717c69bd2a87f4c3))).get ([ce021d7f406c6b40d, c446e3eb91f8f3b47] : List (PortOrder.Rule (edge c717c69bd2a87f4c3))).get 31 15 (by decide) (by decide) (by decide)

theorem c456435f5324748ff : Universal (edge cad3953225d3016c8) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cad3953225d3016c8))).get ([c2217daf1b2c9b1fd, c80672b785d6a517d] : List (PortOrder.Rule (edge cad3953225d3016c8))).get 33 16 (by decide) (by decide) (by decide)

theorem c6b35e0c81b9a84b8 : Universal (edge cc9860b1ed892170a) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc9860b1ed892170a))).get ([c4956999176a85bc1, c7ae4f379a0b86ebc] : List (PortOrder.Rule (edge cc9860b1ed892170a))).get 35 17 (by decide) (by decide) (by decide)

theorem c4e8863be38cc6c31 : Universal (edge ca56d7cab25e49437) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca56d7cab25e49437))).get ([cd91cedcf0113efd6, c00e39557b606abfd] : List (PortOrder.Rule (edge ca56d7cab25e49437))).get 33 16 (by decide) (by decide) (by decide)

theorem c2ca9ac2bdb166711 : Universal (edge cd9bdb2d9f8d6c7ab) 20 :=
  ScoreSeed.by_scores ([c41477baacd26f27f, c31d4f21665902ac8] : List (Rule (edge cd9bdb2d9f8d6c7ab))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge cd9bdb2d9f8d6c7ab) (E:=edge cf834e3dc536f8b42) (by decide) c9ba3cbad10e987ee (by decide))

theorem cc280edc5b7e76b65 : Universal (edge c17de6738a325accf) 24 := by
  intro V _ R law room; exact single cd27e99bf7c0f5809 R law (by change 24≤_; omega)

theorem cf069cc2fcfeca19c : Universal (edge c03fb51eef055ce64) 26 := by
  intro V _ R law room; exact single cd49d12ef3129f849 R law (by change 26≤_; omega)

theorem c03244884e46234e6 : Universal (edge c9b9579bdad570d81) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9b9579bdad570d81))).get ([c0c428b3ff2781d28] : List (PortOrder.Rule (edge c9b9579bdad570d81))).get 28 14 (by decide) (by decide) (by decide)

theorem c5a7fe2b9d25108c1 : Universal (edge cc506c70eafd4b402) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc506c70eafd4b402))).get ([cc8236a010cb86383] : List (PortOrder.Rule (edge cc506c70eafd4b402))).get 32 16 (by decide) (by decide) (by decide)

theorem c9adb9a1243baadc1 : Universal (edge c303146e2a0722f99) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c303146e2a0722f99))).get ([c12220c84f2cb2035] : List (PortOrder.Rule (edge c303146e2a0722f99))).get 34 17 (by decide) (by decide) (by decide)

theorem cc6233f1f039b05b6 : Universal (edge c497bfca60ff3b8f4) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c497bfca60ff3b8f4))).get ([cc0d06a4530101ae8] : List (PortOrder.Rule (edge c497bfca60ff3b8f4))).get 36 18 (by decide) (by decide) (by decide)

theorem c6896d579ab9df0f2 : Universal (edge c6ffbb24cca71632e) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6ffbb24cca71632e))).get ([cb92d3df69c2bd192] : List (PortOrder.Rule (edge c6ffbb24cca71632e))).get 38 19 (by decide) (by decide) (by decide)

theorem c4254e62c8e7aa7d0 : Universal (edge c45ed9493ae589c13) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c45ed9493ae589c13))).get ([c4b39e00dcfc00cdd, cdc7485979ddb8db6] : List (PortOrder.Rule (edge c45ed9493ae589c13))).get 29 14 (by decide) (by decide) (by decide)

theorem ce28d4a083182887b : Universal (edge cb17fa92da806dced) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb17fa92da806dced))).get ([cbe5bd1fa13c5c584, cdaa47d53841e03f8] : List (PortOrder.Rule (edge cb17fa92da806dced))).get 31 15 (by decide) (by decide) (by decide)

theorem c6ad86eb9816848f7 : Universal (edge c9577b1f67485bab1) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9577b1f67485bab1))).get ([ce7971b9dabffb43f, c2d72d315a4879490] : List (PortOrder.Rule (edge c9577b1f67485bab1))).get 33 16 (by decide) (by decide) (by decide)

theorem c26f2a9e861708a54 : Universal (edge c0eb1498a6eba35cb) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0eb1498a6eba35cb))).get ([c93f55dcc968f23d2, c6e7a7e3cfac4dedb] : List (PortOrder.Rule (edge c0eb1498a6eba35cb))).get 35 17 (by decide) (by decide) (by decide)

theorem c87cded43027f2519 : Universal (edge ca664dc3851e85eb7) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca664dc3851e85eb7))).get ([cdf581eb821574236, cf8ee7733ad9d03e1] : List (PortOrder.Rule (edge ca664dc3851e85eb7))).get 37 18 (by decide) (by decide) (by decide)

theorem cab259154f8f07f44 : Universal (edge ce85b601d618a7c02) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce85b601d618a7c02))).get ([c071af0a6afe1c983, cc7a29fe9b7415e53] : List (PortOrder.Rule (edge ce85b601d618a7c02))).get 31 15 (by decide) (by decide) (by decide)

theorem c08fbd0162b65b495 : Universal (edge cca81f5a870448fc2) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cca81f5a870448fc2))).get ([cac30956a4d30c28d, c9321612aa4e121d5] : List (PortOrder.Rule (edge cca81f5a870448fc2))).get 33 16 (by decide) (by decide) (by decide)

theorem c6b48eb1962797856 : Universal (edge c9fd741d1a6a52d19) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9fd741d1a6a52d19))).get ([cd7b7f927d2fecb2e, cd4969dfbaa9e5ac0] : List (PortOrder.Rule (edge c9fd741d1a6a52d19))).get 35 17 (by decide) (by decide) (by decide)

theorem c78a4efee12df547c : Universal (edge c533b5ce9952811fa) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c533b5ce9952811fa))).get ([c3e103521f65ab994, c2385dec6d7f8f9bf] : List (PortOrder.Rule (edge c533b5ce9952811fa))).get 33 16 (by decide) (by decide) (by decide)

theorem cc23333cb4e093e2e : Universal (edge c05c9d74c38c34c96) 24 := by
  intro V _ R law room; exact single c7836ad977793da7c R law (by change 24≤_; omega)

theorem cc8cab2c10ccc3cd9 : Universal (edge cb9684a1cc0c021bc) 26 := by
  intro V _ R law room; exact single c7cda2734d4c5b791 R law (by change 26≤_; omega)

theorem c7416e200532a5af7 : Universal (edge ce22b891a0d68c578) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce22b891a0d68c578))).get ([cd141b67d64ce7f0a] : List (PortOrder.Rule (edge ce22b891a0d68c578))).get 28 14 (by decide) (by decide) (by decide)

theorem ca25f95cf0c138cad : Universal (edge ce69e4beb7d3152d0) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce69e4beb7d3152d0))).get ([cb987cf4ff25844fa] : List (PortOrder.Rule (edge ce69e4beb7d3152d0))).get 32 16 (by decide) (by decide) (by decide)

theorem c371ad6e23530ad73 : Universal (edge cfd3921f0d1ff1c98) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfd3921f0d1ff1c98))).get ([c85777843f6464dc8] : List (PortOrder.Rule (edge cfd3921f0d1ff1c98))).get 34 17 (by decide) (by decide) (by decide)

theorem cf7615583a53b7b15 : Universal (edge c57f07bee95200cf1) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c57f07bee95200cf1))).get ([cfe54c43a14267163] : List (PortOrder.Rule (edge c57f07bee95200cf1))).get 36 18 (by decide) (by decide) (by decide)

theorem c0800257d8782aecc : Universal (edge c559d0095250c11e0) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c559d0095250c11e0))).get ([c36b8253545b46921] : List (PortOrder.Rule (edge c559d0095250c11e0))).get 38 19 (by decide) (by decide) (by decide)

theorem cfade8a225c0b979e : Universal (edge ceafc0cdfee40979a) 16 :=
  LeafCertificates.relabel ceafc0cdfee40979a cd9a2523627eabad8 ([12, 0, 13, 14, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @cee007342637b11bc) (by decide)

def c551611b24c4fa678 : Rule (edge c29fab4c5fa56bb1d) :=
  labelled_rule c29fab4c5fa56bb1d c690222906c16bc86 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @cee67873ff8a7c551) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1453b99e404ed0cc : Universal (edge ccc8f05f095bf158a) 18 :=
  ScoreSeed.by_scores ([c8ab3d5fec368a15a, c1eac8d7af0ff8731] : List (Rule (edge ccc8f05f095bf158a))).get 18 7 10 (by decide) (PortOrder.turn_middle (D:=edge ccc8f05f095bf158a) (E:=edge c90c8a53acba11705) (by decide) c920112ee711541fe (by decide))

theorem cd84b1e4de2683064 : Universal (edge c7dd8dcddf7435b82) 17 :=
  LeafCertificates.relabel c7dd8dcddf7435b82 c4b264a56d3c92b90 ([1, 2, 3, 4, 12, 0, 13, 14, 5, 6, 7, 8, 9, 10, 11, 15]).get false (by decide) (by decide) (by exact @cf3249927a34b4fac) (by decide)

theorem c60bf61ea33e588db : Universal (edge cf9b9102a59d67430) 18 :=
  LeafCertificates.relabel cf9b9102a59d67430 c614f91938b18e7b8 ([1, 2, 3, 4, 12, 0, 13, 14, 5, 6, 7, 8, 9, 10, 11, 15, 16]).get false (by decide) (by decide) (by exact @c6eb8fc974df0da7c) (by decide)

theorem cc6c8667b4ce0ee23 : Universal (edge c97b461b33dd5645e) 19 :=
  LeafCertificates.relabel c97b461b33dd5645e cb46239f4b72304b2 ([1, 2, 3, 4, 12, 0, 13, 14, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8ae5dc1164a43b04) (by decide)

def c9e12729ee93cf923 : Rule (edge cd596058f63650e42) :=
  labelled_rule cd596058f63650e42 c52f8f767734064ff c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cb83aff849a713110) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c207730d832042376 : Rule (edge c8e2bd6d8ac3ffc99) :=
  labelled_rule c8e2bd6d8ac3ffc99 c333a878e83ea8d96 c8f5adcb3d66f1fd7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @cfbf6a6b495314d56) (by decide) (by decide)

def c42268b7284c9f69a : Rule (edge c80150c255c61bf43) :=
  labelled_rule c80150c255c61bf43 cfb9a028e9df6ba5e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cedcc60275fe7adac) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c83af175702a40280 : Rule (edge ca2340dde831e5ed5) :=
  labelled_rule ca2340dde831e5ed5 c9184dcce5ecca8a7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cf97cd8e6cb83fb58) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3124557a6d564a5a : Rule (edge cb496bfbe92940c81) :=
  labelled_rule cb496bfbe92940c81 cf02737fed850a3e8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c8b9bc510a9f703fa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3d532eadedba6e6c : Rule (edge ccb48e11a6f2097ae) :=
  labelled_rule ccb48e11a6f2097ae ce24c4d85b1fb955b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c6d8d917423ee9cb1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce118dabdf875ee62 : Universal (edge ccfe13069b077e2d4) 26 := by
  intro V _ R law room; exact single cc668c8a432831887 R law (by change 26≤_; omega)

noncomputable def cc9dbd3cd3e9f0c47 : PortOrder.Rule (edge cce6a3af7d6b093b5) :=
  PortOrder.labelled cce6a3af7d6b093b5 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb8705b60a163a5cb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb8705b60a163a5cb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb4d18bb752750e38) (by exact @c7227043c9b76d235))
    c4d0d45388a25f5d2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cce6a3af7d6b093b5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb8705b60a163a5cb c506505ea77394bb5) p)) (c4d0d45388a25f5d2 e.1) (c4d0d45388a25f5d2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cf602a8bd16e4e902 : Universal (edge cc3315de86a8d424e) 16 :=
  combine_pieces cc3315de86a8d424e cce21ac009cc76aae c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @c87d4e910a7e02b85) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c4a0fb3a79819b2f9 : Universal (edge cc5c8c35e9054e345) 20 :=
  combine_pieces cc5c8c35e9054e345 c7efec8037d4d31f8 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 10 (by exact @c734d0b6cc137ca9f) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem cbf8ce85f5ef5ee72 : Universal (edge c516cd51c5cc77099) 21 :=
  combine_pieces c516cd51c5cc77099 c56dc5df85b14aa31 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 10 (by exact @c5b6379aec0c8a0b3) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem ceb5f4432b368f957 : Universal (edge cdd92a483803d22d7) 42 :=
  by_window ([cd2683a478428aca1, cb0d704bf30195344] : List (Rule (edge cdd92a483803d22d7))).get 42 0 20 (by decide) (by decide)

theorem s95r0t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cad1b2706365cedde (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cffd78c4503feb99a) (by decide)

def c88ca1aed084dc8ad : Rule (edge c4a85bb0bb15543f5) :=
  labelled_rule c4a85bb0bb15543f5 c0374792c6e479333 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c352897c19da48792) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c187995411c5b00db : Rule (edge cae7dd1ba0a3e4477) :=
  labelled_rule cae7dd1ba0a3e4477 c0aefee5c9b140b6a c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cafe4322dc9348968) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c747ae71af6bec94b : Rule (edge c794e1505994363f7) :=
  labelled_rule c794e1505994363f7 ce701c32a57d663ea c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c20e3f80778297c7d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd2c72a07e04ff583 : Rule (edge cd62d6a5597271707) :=
  labelled_rule cd62d6a5597271707 c6bba12260d35d081 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c7f7714dd43d6f092) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c278b50228315a248 : Rule (edge cd62d6a5597271707) :=
  labelled_rule cd62d6a5597271707 c506505ea77394bb5 c7b63d82fae9e16c5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c44873638dafa7009) (by decide) (by decide)

theorem ca16f9d8d529cae78 : Universal (edge c634e0966045fd0da) 22 :=
  combine_pieces c634e0966045fd0da c99b0d7f110269003 c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 10 (by exact @cf6a93979d73da06b) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c0f1c082bb373e1e9 : Universal (edge c371feceaa857a302) 27 :=
  combine_pieces c371feceaa857a302 c317ad1db70535181 c767e3e2cfe3bc60c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 16 (by exact @c980f4f10a108b4b6) (by exact @c28f1205d3b3c9e32) (by decide) (by decide)

def ca10350b7978d13be : Rule (edge c1c0b4d47d2abdc21) :=
  labelled_rule c1c0b4d47d2abdc21 c45ed36c5632d92ae cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @c19b8117560ea3f80) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

def cc261b0f7451c1724 : Rule (edge cda15b665f36b297d) :=
  labelled_rule cda15b665f36b297d ca97df8f47d07cc69 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c9f6ddf0fb06d4398) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd9efa283539d2e6d : Rule (edge c6eeafd37b56d834b) :=
  labelled_rule c6eeafd37b56d834b c7e47e26bfe89a520 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c62068b212fe9ff95) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb30cc1e7b4611a82 : Rule (edge cd78ea0cd13937b30) :=
  labelled_rule cd78ea0cd13937b30 cb2ae17cae3fd8941 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c0856fbb73cd326c0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c840b56085d136b1b : Rule (edge ca51802697f9a225a) :=
  labelled_rule ca51802697f9a225a ca826e65963de5a46 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cd6b2dcdf2f659095) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c021fcfc89298415f : Rule (edge ca51802697f9a225a) :=
  labelled_rule ca51802697f9a225a c506505ea77394bb5 c1f60b19335bb3d96 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c89865b5db4beffdb) (by decide) (by decide)

def c7ba7ed576814a561 : Rule (edge c9d5d73e73754e76e) :=
  labelled_rule c9d5d73e73754e76e c376b2194cb774065 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c9bbd573cd6e70f31) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c461e3378714709ed : Rule (edge c1bb45a4bc0cbb6d6) :=
  labelled_rule c1bb45a4bc0cbb6d6 c2007f0a1985a357d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cc88e12b4ec0e5c13) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8a298db3a9706d4a : Rule (edge c4f557e47b81c57ce) :=
  labelled_rule c4f557e47b81c57ce c0f6c2adfbfb9e46f c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c7010dc21e21fe728) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c39f1386019482bbe : Rule (edge c4f557e47b81c57ce) :=
  labelled_rule c4f557e47b81c57ce c506505ea77394bb5 c6b93a2d009cb2fe3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cb762605d0c455f68) (by decide) (by decide)

def ce04b946f5da88ffb : Rule (edge c032c3980f29d3936) :=
  labelled_rule c032c3980f29d3936 ce15e06521faa8e4a c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cd6bb078b4d5b11af) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c89c65594f1763dac : Rule (edge c032c3980f29d3936) :=
  labelled_rule c032c3980f29d3936 c506505ea77394bb5 c8418c29745d1df30 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cc53fd727ee93864e) (by decide) (by decide)

theorem cf8f4db25648f1c3d : Universal (edge c2b0a4f1324de279a) 26 := by
  intro V _ R law room; exact single c20c83c5538d81930 R law (by change 26≤_; omega)

theorem c543acb4cf876886d : Universal (edge c046ff8468ba7fa7b) 31 :=
  ScoreSeed.by_scores ([c2ee5a745e97a957a, c54da6e6984c06101] : List (Rule (edge c046ff8468ba7fa7b))).get 31 13 19 (by decide) (PortOrder.turn_middle (D:=edge c046ff8468ba7fa7b) (E:=edge c7d2dd10cfe78d90a) (by decide) cb501241329d58155 (by decide))

def c10ad978855724029 : Rule (edge c39e86713ef55dd93) :=
  labelled_rule c39e86713ef55dd93 c24e7bd595942c921 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c22e69e680da4eeb6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb23fac152830d95a : Universal (edge c7c27fa350740a1e3) 21 :=
  combine_pieces c7c27fa350740a1e3 cd81b5174337b8d6a c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 10 (by exact @c3b21f4f778a586b0) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def cbb651d2259c8f8a8 : Rule (edge cf21e6e5cf67db34e) :=
  labelled_rule cf21e6e5cf67db34e c90ff034bfcdcb7fc c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c1e6b6cbd3809e379) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc42d42c23c351769 : Universal (edge c586b0029e7621768) 24 :=
  LeafCertificates.relabel c586b0029e7621768 c6f1bb928ec8a7835 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @cdc9c453805c103f2) (by decide)

theorem c297c0a5cd712c229 : Universal (edge c7d78671ffe883682) 23 :=
  combine_pieces c7d78671ffe883682 c45ed36c5632d92ae c83f94773871d9189 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 13 (by exact @c19b8117560ea3f80) (by exact @c2b47d0dc708b7aa6) (by decide) (by decide)

theorem s96r0t1 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 0 1) 31 :=
  SingleCatalog.placed _ c2eff4c8dda52a807 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c6c58646b826da528) (by decide)

def c4783559a5babde92 : Rule (edge c680ae78eb4aa5273) :=
  labelled_rule c680ae78eb4aa5273 c506505ea77394bb5 c7b961d315a23c063 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c1d60711506e41a88) (by decide) (by decide)

def c5b8a76b0646e406a : Rule (edge cbc24d2915519006c) :=
  labelled_rule cbc24d2915519006c cb4987f3f7d1175e0 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cbfed203e8b299e28) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cab1a14a21f8f91fb : Universal (edge cccc167781f549ae8) 21 :=
  combine_pieces cccc167781f549ae8 c7418b8638e50187b c26f6e9f007b1a505 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @cbb14a10011d92a8e) (by exact @c1b27e4d7d1f3ee83) (by decide) (by decide)

def cf89176e60a882d4c : Rule (edge c6fc7e6abba4b3a41) :=
  labelled_rule c6fc7e6abba4b3a41 c610b7f39ce6e06a1 c60615b7de6296139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @ca6787f36166d8e34) (by decide) (by decide)

def c49edae28925e5606 : Rule (edge c80db3b3e52a57df1) :=
  labelled_rule c80db3b3e52a57df1 c739f1ea155e1b1ee c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c3b860176dd787456) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2ebf6422eb26ae93 : Rule (edge c80db3b3e52a57df1) :=
  labelled_rule c80db3b3e52a57df1 c8fc51f7eb37c7936 c60615b7de6296139 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @ca6787f36166d8e34) (by decide) (by decide)

def cddede9e1546b1599 : Rule (edge c1494fb302915817a) :=
  labelled_rule c1494fb302915817a c8fde20e6022c4cdd c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c4b7863f74edf43f8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c567faecf5234a3bc : Universal (edge c93c9107ee0b39c17) 21 :=
  combine_pieces c93c9107ee0b39c17 c7418b8638e50187b c0b7cc264a0d0701e ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @cbb14a10011d92a8e) (by exact @ca4276cee660a1647) (by decide) (by decide)

def c06e375c0f233f677 : Rule (edge c2912ff79c399f5e1) :=
  labelled_rule c2912ff79c399f5e1 c23c160a343dda29e c7b0d575703289cdb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c9e7a858da51c63c1) (by decide) (by decide)

theorem c22f79631ead9da51 : Universal (edge c3d7b232177d076af) 18 :=
  LeafCertificates.relabel c3d7b232177d076af c12c88b8ffc33607b ([10, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @c8332a788520936b4) (by decide)

theorem s97r1t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 1 0) 31 :=
  SingleCatalog.placed _ cef41208a24706474 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c71abf67cf0096b6a) (by decide)

def cf39eb57708695f2a : Rule (edge ca0135462ff8a0f3c) :=
  labelled_rule ca0135462ff8a0f3c cf066c467427b3afc c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cc022d25cb3df6d33) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbd65b5eeb0504ace : Rule (edge cfda74c15440ffff3) :=
  labelled_rule cfda74c15440ffff3 c119c23093170293c c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c6861a92ca36705d3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ced5859fe5cbbc169 : Rule (edge cfda74c15440ffff3) :=
  labelled_rule cfda74c15440ffff3 c506505ea77394bb5 caf7b13cdb724edcd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1675dab61732cd21) (by decide) (by decide)

theorem cf5a9a102ce547ad7 : Universal (edge c78614ffae6c4f246) 23 :=
  combine_pieces c78614ffae6c4f246 c12bc9d2d51907628 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 10 (by exact @c1b896601ace80f67) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem cd808d95d241d717d : Universal (edge c1d35a9f83248ba6d) 23 :=
  LeafCertificates.relabel c1d35a9f83248ba6d c1ade28b1c8fc1368 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @cc4b16d3428af0e9b) (by decide)

def cecf73f2742726994 : Rule (edge c25d04055ace3cbe0) :=
  labelled_rule c25d04055ace3cbe0 c506505ea77394bb5 cbff0deadd604f7d6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c587b6782160b08cf) (by decide) (by decide)

def c4da4aa1ff3d474c0 : Rule (edge cf21daef03f6fc13a) :=
  labelled_rule cf21daef03f6fc13a ce96b1e8f0300a14b c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cb18949abdfb9e67e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c34e09aad18f87043 : Rule (edge c9337a0ebc2a6a7e9) :=
  labelled_rule c9337a0ebc2a6a7e9 c506505ea77394bb5 c1b442b04b463dbb7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c632918d4dae8a488) (by decide) (by decide)

def cc3208ee96acd1c06 : Rule (edge ce3be0f5e05f280da) :=
  labelled_rule ce3be0f5e05f280da caa3ac81f64e72892 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c43d307964f9683e6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce2d2444785c926ad : Rule (edge ce3be0f5e05f280da) :=
  labelled_rule ce3be0f5e05f280da c506505ea77394bb5 ce154bd433fc5c277 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cea1bfc4674e7a85e) (by decide) (by decide)

theorem c9c4550b41bfe9812 : Universal (edge cfc05b6f75dbfcd2d) 21 :=
  combine_pieces cfc05b6f75dbfcd2d c7418b8638e50187b c6bb0fc52d3b2f944 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @cbb14a10011d92a8e) (by exact @c27a7454feaedfaef) (by decide) (by decide)

def c5e335ebba48e3075 : Rule (edge c5d1e8f58dafbe77e) :=
  labelled_rule c5d1e8f58dafbe77e ce0ecbbfe53e14e36 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cc28e964dd2a97708) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6c98dc5d85e54c4c : Rule (edge c4f1578ecf133c2c7) :=
  labelled_rule c4f1578ecf133c2c7 c506505ea77394bb5 c2960ea8b1704ed3a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c2ee8c9373ae57b32) (by decide) (by decide)

def c5372dd2b8671b650 : Rule (edge c7284821950865236) :=
  labelled_rule c7284821950865236 c4fcb568217ef66bd c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c77a82c690b9da4d1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s98r1t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 1 0) 31 :=
  SingleCatalog.placed _ cef41208a24706474 (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c71abf67cf0096b6a) (by decide)

def c48f6e56bb6985425 : Rule (edge cde422ba49201fbb9) :=
  labelled_rule cde422ba49201fbb9 c506505ea77394bb5 cdd7efc0a0a8ce39e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ca7adf9b784774ca9) (by decide) (by decide)

theorem c54e8b4fcd6db4e42 : Universal (edge c49d9e6a185c8eab4) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c49d9e6a185c8eab4))).get ([cc8f47d872fc51139] : List (PortOrder.Rule (edge c49d9e6a185c8eab4))).get 30 15 (by decide) (by decide) (by decide)

theorem c19beab9131f468f9 : Universal (edge c513b54f0c2fc709d) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c513b54f0c2fc709d))).get ([c3ab9b14a98ed8130] : List (PortOrder.Rule (edge c513b54f0c2fc709d))).get 32 16 (by decide) (by decide) (by decide)

theorem c76abfa958e085ec4 : Universal (edge c5d9162a1108f83d2) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5d9162a1108f83d2))).get ([c5c5f3a61c03e09bd] : List (PortOrder.Rule (edge c5d9162a1108f83d2))).get 34 17 (by decide) (by decide) (by decide)

theorem ced1452ccf60c798f : Universal (edge c831a8d0c3977a215) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c831a8d0c3977a215))).get ([cfb330e58b79b68b9] : List (PortOrder.Rule (edge c831a8d0c3977a215))).get 36 18 (by decide) (by decide) (by decide)

theorem c28670bb50550630a : Universal (edge c25c3d2517b95bb37) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c25c3d2517b95bb37))).get ([c0193f48bb7d5b50e] : List (PortOrder.Rule (edge c25c3d2517b95bb37))).get 38 19 (by decide) (by decide) (by decide)

theorem c5f975c8cf2c42f22 : Universal (edge ca09621666114eb86) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca09621666114eb86))).get ([c0dec11281768167f] : List (PortOrder.Rule (edge ca09621666114eb86))).get 40 20 (by decide) (by decide) (by decide)

theorem c337cbd9a26a87ac3 : Universal (edge ce7cde7f05c98c434) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce7cde7f05c98c434))).get ([cc437784e20daf539] : List (PortOrder.Rule (edge ce7cde7f05c98c434))).get 42 21 (by decide) (by decide) (by decide)

theorem c9c618ca93160c223 : Universal (edge c7339f6768b6e06a9) 18 :=
  combine_pieces c7339f6768b6e06a9 cca5f3e1c1227d7de ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 8 (by exact @c7ae9343e394677b5) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c91a582ccf2185d18 : Universal (edge cd24ad86af7d56682) 18 :=
  ScoreSeed.by_scores ([c9449261d23cc8069, cba4912fcd04dbdef, caeec4c4d6c36062e] : List (Rule (edge cd24ad86af7d56682))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge cd24ad86af7d56682) (E:=edge c8dec172267d652b8) (by decide) c7b20f0d71d22f24c (by decide))

theorem cc271bc748472e3ba : Universal (edge cd26fccf04417435f) 20 :=
  LeafCertificates.relabel cd26fccf04417435f cb5e1a7131de6701f ([1, 0, 8, 9, 10, 11, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @cabf53a0a6b0ecf6d) (by decide)

def cdc440fe9c76f22a4 : Rule (edge cca45465eaa97599d) :=
  labelled_rule cca45465eaa97599d c4dcbda741d1504ab c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c620361d64ec1183f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbaa06acc3b9757fe : Rule (edge ce1ed188c6652623d) :=
  labelled_rule ce1ed188c6652623d c506505ea77394bb5 ccc02b9a42db07bc7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c7e318e7c43a8e1f1) (by decide) (by decide)

def c27d1046e206bb092 : Rule (edge c579ba573a03654a6) :=
  labelled_rule c579ba573a03654a6 c04c5c9c52b59b49a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c05088c031723d83d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cff689a5877d1abec : Universal (edge c5b720621445e9aff) 15 :=
  combine_pieces c5b720621445e9aff cc75d4a35d0cdd7f6 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @c2a80cc858f0d06cc) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c0d46e54e54ad3280 : Rule (edge ca7ce1ed9074c2f0b) :=
  labelled_rule ca7ce1ed9074c2f0b c7962faee7b14f33a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c581493494abe134c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1edbc762c7dab78c : Rule (edge c2983d735961a2445) :=
  labelled_rule c2983d735961a2445 c66ceda11ba9e10c1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @c1a4ea11666ae92b6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c161eef6898c298ad : Rule (edge cfa72af6dd10b3bcd) :=
  labelled_rule cfa72af6dd10b3bcd c506505ea77394bb5 cd99505026b9f70c0 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c865e6f7c932350ea) (by decide) (by decide)

def cdcf655484ef67b28 : Rule (edge c2983d735961a2445) :=
  labelled_rule c2983d735961a2445 c0ac2352b3caf5ecb c9ad4a177f8f2fad2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c8d4eac271f14f9b5) (by decide) (by decide)

theorem c3075cb5bd2f62fc4 : Universal (edge cd8aae61117f317da) 24 :=
  combine_pieces cd8aae61117f317da c45ed36c5632d92ae c77461f94af6efb2d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 14 (by exact @c19b8117560ea3f80) (by exact @c378dd8701776011e) (by decide) (by decide)

def cedf3e20f78908bf9 : Rule (edge cef8fb465ea6508e7) :=
  labelled_rule cef8fb465ea6508e7 c506505ea77394bb5 c4bc81ae028bf2152 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c7577f946640ba685) (by decide) (by decide)

def c9cd1307d34e75cfe : Rule (edge cd00582c0e7d4620c) :=
  labelled_rule cd00582c0e7d4620c c24ffee5d32aab04e c9ad4a177f8f2fad2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @c8d4eac271f14f9b5) (by decide) (by decide)

def c8cbcefd26a92ee92 : Rule (edge c0883da00d786cf08) :=
  labelled_rule c0883da00d786cf08 c976563b8576c7d1c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c91740e7904ef73ca) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce43508a0475e45aa : Universal (edge c0da816f2614446fc) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0da816f2614446fc))).get ([c3ab347d6cfcd735e, c6e49a6921e379b50] : List (PortOrder.Rule (edge c0da816f2614446fc))).get 36 18 (by decide) (by decide) (by decide)

theorem c77a5d3b4881240e2 : Universal (edge cf1fd83106a3de384) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf1fd83106a3de384))).get ([c972f8efb5bd67573, cb3e7e5c19e3b3ff4] : List (PortOrder.Rule (edge cf1fd83106a3de384))).get 38 19 (by decide) (by decide) (by decide)

def cd08abc20c561df02 : Rule (edge c58e4b881923a3c0f) :=
  labelled_rule c58e4b881923a3c0f ca9bd5403e3252dfd c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @c4b24f7b567f6bab1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbeeb000d79aadd80 : Rule (edge cce6366031d6bca25) :=
  labelled_rule cce6366031d6bca25 c506505ea77394bb5 c48f07eb7d658b98c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c9ebad78669bf956d) (by decide) (by decide)

theorem cd5e0e36a8ab218eb : Universal (edge c8c16d030c5b5eb60) 22 :=
  LeafCertificates.relabel c8c16d030c5b5eb60 c60615b7de6296139 ([1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6, 12]).get false (by decide) (by decide) (by exact @ca6787f36166d8e34) (by decide)

theorem cb25f2bb223b38a5b : Universal (edge c1ad382fd3def130a) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1ad382fd3def130a))).get ([c512ee387d4c814ef, c70584067b0cafc39, c1112490a650fc295] : List (PortOrder.Rule (edge c1ad382fd3def130a))).get 33 16 (by decide) (by decide) (by decide)

theorem cea04f17832a0a25f : Universal (edge cb5fe7bd7ea2ae87a) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb5fe7bd7ea2ae87a))).get ([c9f7efe02c0383b95, c6a99a69bc68490c7] : List (PortOrder.Rule (edge cb5fe7bd7ea2ae87a))).get 36 18 (by decide) (by decide) (by decide)

noncomputable def c6569b0a909492c96 : PortOrder.Rule (edge cc4a61bbe4ebe3eb4) :=
  PortOrder.labelled cc4a61bbe4ebe3eb4 (PortOrder.four 0 5 12 0) (PortOrder.four 0 8 15 0) (PortOrder.four 0 20 15 0)
    (PortOrder.forests c506505ea77394bb5 ce7947ca6cbb01957 c50dccfd119e682f0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ce7947ca6cbb01957 c50dccfd119e682f0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c6e65cb480d534c6c) (by exact @c1d3bfecc4691c3bd) (by exact @c7227043c9b76d235))
    c6a24d5034998106b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc4a61bbe4ebe3eb4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ce7947ca6cbb01957 c50dccfd119e682f0 c506505ea77394bb5) p)) (c6a24d5034998106b e.1) (c6a24d5034998106b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s100pruned (j e : ℕ) (small : 12+j<21) (enough : s100coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c367f16fffa4e5c89) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdc777288a380af6f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c51cc73993e80a872) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c162e3e082bd36d94 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb7687560dd3f7a06) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2cc97eeb366fbed2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc06aafb92110aa79) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cab9f4f6c9ee7b642 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c1e69c10224b980e4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0b0de2541566d8e9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c2fde4b3f66b5b1b2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6cc557c23e0b9818 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c53466495f2316c3b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c765292d38e14360f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ce8115333549e4fa2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb0d92f0e0dbae6dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c8c9ca9cd9438d65a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7f340409e02a53e2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c3b950093bc681bf7) (by omega)

theorem c70d9b7e2d744d1cb : Universal (edge c43b0a7b87d4962a4) 17 :=
  combine_pieces c43b0a7b87d4962a4 cca5f3e1c1227d7de c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 7 (by exact @c7ae9343e394677b5) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c52c1fc40dbb35f55 : Rule (edge c5b05524c1d26c663) :=
  labelled_rule c5b05524c1d26c663 cde4de4ed59254055 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c7b1bbda26e130339) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c01df4dc67607e2a7 : Rule (edge c355c736764a084b3) :=
  labelled_rule c355c736764a084b3 c97ac6a861a3f4dc9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c80706369adcd5921) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c89cb7a82ce7e2968 : Universal (edge cde5e325794efac0a) 20 :=
  combine_pieces cde5e325794efac0a c5f1d1b975d8d5a16 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12]).get
    20 7 (by exact @c7b9061a75e30c3ae) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem c20be328c2d905278 : Universal (edge c55c2cdb3e16dc26c) 15 :=
  combine_pieces c55c2cdb3e16dc26c cc30a472019852026 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @cd72cbd08216746e5) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c3e6563d47d9e86db : Universal (edge cd32369bdf4e8485a) 13 :=
  LeafCertificates.relabel cd32369bdf4e8485a ce8d6ecdbb0f84d3f ([4, 7, 8, 9, 10, 1, 0, 2, 3, 5, 6]).get true (by decide) (by decide) (by exact @c879a72a007ccf1db) (by decide)

theorem ca164a63f053e6a3c : Universal (edge cf3239bdab14e41a6) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf3239bdab14e41a6))).get ([c52e12ddd6d948991, c9ebf651e56c89add, c7e83c23a1a97e401] : List (PortOrder.Rule (edge cf3239bdab14e41a6))).get 35 17 (by decide) (by decide) (by decide)

theorem c350e10eb3aeec71c : Universal (edge c18c7ad42125f47b1) 20 :=
  ScoreSeed.by_scores ([ca7639090e079f293, c2048ab47b26db7ab] : List (Rule (edge c18c7ad42125f47b1))).get 20 9 12 (by decide) (PortOrder.turn_middle (D:=edge c18c7ad42125f47b1) (E:=edge c91fe80eec490456d) (by decide) cb1bb57c2ddc7e46c (by decide))

theorem c170f466ab492ab91 : Universal (edge c5d664544a1877aac) 16 :=
  combine_pieces c5d664544a1877aac cca5f3e1c1227d7de c3e2c7fa60d5aaeb4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3]).get
    16 6 (by exact @c7ae9343e394677b5) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c84bf6fe08e5f0556 : Universal (edge cd6440d0e73590427) 19 :=
  combine_pieces cd6440d0e73590427 c5ebfcd6d45ec0bfb cd26479f091f151f0 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 11 (by exact @c72ea01229ed7a67b) (by exact @c2a0fe8097710f5bb) (by decide) (by decide)

theorem c3ce5ad68feecf0e4 : Universal (edge ce4b21771743e78d7) 18 :=
  combine_pieces ce4b21771743e78d7 cffa103db2123e42a cae44a7f27cdab4cf ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @c62f9716c9c4bbefe) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

def c27e87d62bbe499f4 : Rule (edge c61530645729ee842) :=
  labelled_rule c61530645729ee842 c056fbb07c4032a5f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c072dfd332fd3d80e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cacae51cc6aa99c98 : Universal (edge cbc03b142d37933b1) 19 :=
  combine_pieces cbc03b142d37933b1 cca5f3e1c1227d7de c27f045482b4c24b2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 9 (by exact @c7ae9343e394677b5) (by exact @c76806c73759d4979) (by decide) (by decide)

def cc378739a7da5d05a : Rule (edge cc5097b684cf85516) :=
  labelled_rule cc5097b684cf85516 c19175f157aa543b5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ca5b25b69a354fe67) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c83b37cf24476a2f0 : Universal (edge c80a4234e40c62421) 21 :=
  combine_pieces c80a4234e40c62421 cca5f3e1c1227d7de c34c48e5c53b21761 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 11 (by exact @c7ae9343e394677b5) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

theorem cce8a685aca39335d : Universal (edge c93c01380878b9677) 23 :=
  combine_pieces c93c01380878b9677 cca5f3e1c1227d7de c96c41e37559dd2b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 13 (by exact @c7ae9343e394677b5) (by exact @cbc9e560ed3051062) (by decide) (by decide)

theorem cc38d7cac99a94123 : Universal (edge c996163ca9a30cbaf) 25 :=
  combine_pieces c996163ca9a30cbaf cca5f3e1c1227d7de cc75d4a35d0cdd7f6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 15 (by exact @c7ae9343e394677b5) (by exact @c2a80cc858f0d06cc) (by decide) (by decide)

theorem c987282bd691bbc92 : Universal (edge c06e622665a2f0be5) 18 :=
  ScoreSeed.by_scores ([cb07aae33d30e49e8, ce329989a41d77dc6, c840604b150ba6d57] : List (Rule (edge c06e622665a2f0be5))).get 18 5 9 (by decide) (PortOrder.turn_middle (D:=edge c06e622665a2f0be5) (E:=edge cb6688d6f54b4858d) (by decide) c345c4b9179e7289c (by decide))

theorem c6279fc43b9641d10 : Universal (edge c637fb9e8d4680d19) 21 :=
  combine_pieces c637fb9e8d4680d19 cca5f3e1c1227d7de c16c79a23bb67a484 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 11 (by exact @c7ae9343e394677b5) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem caca9eaea49e5e187 : Universal (edge caacf784e6e086203) 23 :=
  combine_pieces caacf784e6e086203 cca5f3e1c1227d7de c1e9a23e9944f1979 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 13 (by exact @c7ae9343e394677b5) (by exact @cc1895bc35dc55235) (by decide) (by decide)

theorem cd5bae5973c59c8b5 : Universal (edge c6e8273286d107efb) 21 :=
  combine_pieces c6e8273286d107efb cca5f3e1c1227d7de c93b14bb413803bef ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 11 (by exact @c7ae9343e394677b5) (by exact @ca8cc91cba6c44042) (by decide) (by decide)

theorem c6f8cefe3b582f7ee : Universal (edge c84d135e71c42620f) 22 :=
  by_window ([c0b2dd4cf60fa11c9] : List (Rule (edge c84d135e71c42620f))).get 22 11 0 (by decide) (by decide)

theorem cdc464812a2dc1fc7 : Universal (edge c5705003c13e702f1) 26 := by
  intro V _ R law room; exact single ca84a7251a6925404 R law (by change 26≤_; omega)

theorem cfa546fa4023c68e0 : Universal (edge ce25487b55a73e214) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce25487b55a73e214))).get ([cd0bb8db9603600e8] : List (PortOrder.Rule (edge ce25487b55a73e214))).get 28 14 (by decide) (by decide) (by decide)

theorem c3211fa01780bb575 : Universal (edge c8f285f425d9ff47b) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8f285f425d9ff47b))).get ([c722f8c7c3c383403] : List (PortOrder.Rule (edge c8f285f425d9ff47b))).get 36 18 (by decide) (by decide) (by decide)

theorem cc1d04125df940b6d : Universal (edge c405b62de582deb08) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c405b62de582deb08))).get ([c2369a76ca774d596] : List (PortOrder.Rule (edge c405b62de582deb08))).get 42 21 (by decide) (by decide) (by decide)

def c52673f4bbbada3ef : Rule (edge c02053c488708e79f) :=
  labelled_rule c02053c488708e79f c506505ea77394bb5 c944608cd1172aaf6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c0b3199e0dd0d7159) (by decide) (by decide)

def c777867bfcffdcca3 : Rule (edge c02053c488708e79f) :=
  labelled_rule c02053c488708e79f c9fcb13c7d3693343 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @c50340773230ae8a5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c77a22a4bc1901e2e : Rule (edge c9e40aba7027c6835) :=
  labelled_rule c9e40aba7027c6835 c506505ea77394bb5 cc3d0ffd993e06ef4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ceba3152a350e47a0) (by decide) (by decide)

def cc8bfae9fbdd07df9 : Rule (edge c9e40aba7027c6835) :=
  labelled_rule c9e40aba7027c6835 c6031979828048c3d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @cb232151f6d2ce0ec) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c041dc41c303457e9 : Rule (edge c4124c24d15dbdd22) :=
  labelled_rule c4124c24d15dbdd22 c506505ea77394bb5 c3ba80ef199c5e35b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c454587355352683f) (by decide) (by decide)

def c4f57a8ac9197ca26 : Rule (edge c4124c24d15dbdd22) :=
  labelled_rule c4124c24d15dbdd22 c708a9566c6774d02 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @cdb69ad2bc8bf027c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c664c68f81b8bc7dd : Universal (edge c786ab577b7892d7b) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c786ab577b7892d7b))).get ([cf938462a4f8917f9] : List (PortOrder.Rule (edge c786ab577b7892d7b))).get 36 18 (by decide) (by decide) (by decide)

theorem cb5f8b68aa44e8084 : Universal (edge cfcd3ddb8b6ecaada) 25 :=
  combine_pieces cfcd3ddb8b6ecaada cd7f8bf509a7fee42 c879e55f3b6095d49 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @caf1a4720be706aab) (by exact @c2b21e96c6d729b8e) (by decide) (by decide)

theorem c4dfca463e20740d3 : Universal (edge c397d0be0e58b6390) 27 :=
  combine_pieces c397d0be0e58b6390 cd7f8bf509a7fee42 c65ce7c6162a7f05b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @caf1a4720be706aab) (by exact @c63bf7fb149f6b104) (by decide) (by decide)

theorem c7a1558e8fa69ca79 : Universal (edge c54d646e50eb1bd66) 29 :=
  combine_pieces c54d646e50eb1bd66 cd7f8bf509a7fee42 c5aa4fac8dbed008d ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    18 19 (by exact @caf1a4720be706aab) (by exact @c9f39d984d8e70168) (by decide) (by decide)

def c15cf9497102e1b13 : Rule (edge caad6edc805972b47) :=
  labelled_rule caad6edc805972b47 c72c8905df6455fc2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @c9b2618bcaba326df) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c62f8264615e2ec9e : Rule (edge ce5573e9b1f6f94d0) :=
  labelled_rule ce5573e9b1f6f94d0 c950286ea5b50f394 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @cc47096905d91caef) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfc014bbd9bd04c6d : Universal (edge cbd17c986f691cef1) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbd17c986f691cef1))).get ([cd7e63da02486bc5a] : List (PortOrder.Rule (edge cbd17c986f691cef1))).get 36 18 (by decide) (by decide) (by decide)

def c6f9cfbad34b0b6b8 : Rule (edge c58918beb7ac1e88e) :=
  labelled_rule c58918beb7ac1e88e cb7c1f1692d518c8f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    25 0 (by exact @cd6a08d9535ccf478) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c31a7a55f8046d5ab : Universal (edge c6a21a7012cd0c290) 27 :=
  combine_pieces c6a21a7012cd0c290 cd7f8bf509a7fee42 cd652fcd5f907d8de ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @caf1a4720be706aab) (by exact @c3e27358ee75b2797) (by decide) (by decide)

def c413e50dd489de98f : Rule (edge c922ed9acd3a37a6a) :=
  labelled_rule c922ed9acd3a37a6a cb04588e88851ba99 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @c51f055e7dc076dc5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s102r1t2 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 1 2) 36 :=
  SingleCatalog.placed _ c0f15ceead52ed383 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ccd4f5b6384c9207e) (by decide)

theorem c4efa63e4d5547874 : Universal (edge c932dbe469da7b072) 21 :=
  LeafCertificates.relabel c932dbe469da7b072 c453e0f34c46340ce ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @c8cdd5aff6b8a3cdf) (by decide)

def c5dabf2a6ca65eca2 : Rule (edge cff0d1f35b74e27db) :=
  labelled_rule cff0d1f35b74e27db ce5def412b7628f76 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    25 0 (by exact @c6570521348046bc6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc30f7b8b535f5d37 : Universal (edge c1c40d6ea5a7fc4c2) 22 :=
  by_window ([c6464f205e4044460] : List (Rule (edge c1c40d6ea5a7fc4c2))).get 22 0 11 (by decide) (by decide)

theorem c2ad204b9302d26b3 : Universal (edge c3de96e0445127124) 18 :=
  combine_pieces c3de96e0445127124 ccbc70f940fcd3aea c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c6c29a0facb5ac3d1) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cb842f6cf333a3a1b : Rule (edge c72a7c788dec16406) :=
  labelled_rule c72a7c788dec16406 c4781a4657d72e7b6 c7f9379f26f4f3ceb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c17afafd4a274caa9) (by decide) (by decide)

def c830985e49a225586 : Rule (edge c99c05e9b956d61de) :=
  labelled_rule c99c05e9b956d61de c72b9b34a3ae97d21 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c4447bd452cd50923) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c990599dca7a845aa : Rule (edge cf78f6467ac8da5c1) :=
  labelled_rule cf78f6467ac8da5c1 c4781a4657d72e7b6 c41dfc204a4519902 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @c15501e73ff928197) (by decide) (by decide)

def cd0451c05a2adc332 : Rule (edge c7b2bc37d1ce531d8) :=
  labelled_rule c7b2bc37d1ce531d8 c506505ea77394bb5 c41dfc204a4519902 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c15501e73ff928197) (by decide) (by decide)

theorem c23061124efa74d40 : Universal (edge cc5c7dd3f4db24012) 22 :=
  by_window ([ca3be6cbb1305b97b, cf32fa74f8b07efe6] : List (Rule (edge cc5c7dd3f4db24012))).get 22 11 0 (by decide) (by decide)

theorem cb1d6952196dafc47 : Universal (edge c288148ee380c37fa) 21 :=
  combine_pieces c288148ee380c37fa c291de2b366c216b5 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @c2c7927454ea4500e) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem c5d0491a5873406bb : Universal (edge c37987247e51d93c6) 18 :=
  combine_pieces c37987247e51d93c6 c291de2b366c216b5 cae44a7f27cdab4cf ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 8 (by exact @c2c7927454ea4500e) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

theorem c2a2edc2106d43130 : Universal (edge c1faef476412cef0d) 18 :=
  LeafCertificates.relabel c1faef476412cef0d c317ad1db70535181 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c980f4f10a108b4b6) (by decide)

def cdbe8d8cb1f3dde3e : Rule (edge c74997b307d6a69c3) :=
  labelled_rule c74997b307d6a69c3 cdb339c0fd3f78dd6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c3fc7f9e805f42713) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c53ce1cef892a400d : Rule (edge c74997b307d6a69c3) :=
  labelled_rule c74997b307d6a69c3 c4781a4657d72e7b6 c1e88070dafa6116c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @ccedda6a74ce881f0) (by decide) (by decide)

def c7c467ccb4da421b8 : Rule (edge c3db6b6dee3ad21ea) :=
  labelled_rule c3db6b6dee3ad21ea c86ed71649956d120 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c1fa8ea5b78c1ed71) (by exact @c23283b870e88006f) (by decide) (by decide)

def c42755164f2e30317 : Rule (edge c26894e04b8744ef7) :=
  labelled_rule c26894e04b8744ef7 c4781a4657d72e7b6 c2872242c7ebe6aed ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c3260ea8573a1e905) (by decide) (by decide)

def cc9e8e0287cc072f9 : Rule (edge c5c284ce6d01ebc9d) :=
  labelled_rule c5c284ce6d01ebc9d c506505ea77394bb5 c2872242c7ebe6aed ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c3260ea8573a1e905) (by decide) (by decide)

def cb405391f0a1b0606 : Rule (edge c12c874663d71969b) :=
  labelled_rule c12c874663d71969b c4781a4657d72e7b6 c397b3eac15589d6f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 21 (by exact @cd06fbaed28e3fe49) (by exact @c6cc70cfbf8862d34) (by decide) (by decide)

def c13cac0982ba5af2c : Rule (edge c33ebf6ed8d26fa27) :=
  labelled_rule c33ebf6ed8d26fa27 c86ed71649956d120 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @c1fa8ea5b78c1ed71) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c54f8f3f37a06117b : Universal (edge caebd872bfb4a5123) 21 :=
  combine_pieces caebd872bfb4a5123 c824eaafa507dcc57 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @c0dfd688298517a27) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem c73880714bd8f4097 : Universal (edge cf48dd4b992d5b784) 16 :=
  LeafCertificates.relabel cf48dd4b992d5b784 c93ec1b9d1faec05c ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c4ee35e5d484a4b84) (by decide)

def cef21ccf7a76f4cca : Rule (edge c5c42811329a4e7a3) :=
  labelled_rule c5c42811329a4e7a3 c86ed71649956d120 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    11 6 (by exact @c1fa8ea5b78c1ed71) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c24e26ea5f834441e : Rule (edge cd1a17486f676406e) :=
  labelled_rule cd1a17486f676406e c4781a4657d72e7b6 c1c5ed17566551535 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c18f0fc1a96806750) (by decide) (by decide)

def c9a58864c24dcc489 : Rule (edge c022ed55d371e8f4c) :=
  labelled_rule c022ed55d371e8f4c c506505ea77394bb5 c1c5ed17566551535 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c18f0fc1a96806750) (by decide) (by decide)

def cca7921ea81d6bb55 : Rule (edge c799d8e9e856c78c3) :=
  labelled_rule c799d8e9e856c78c3 cc679e523a5f81fb3 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3)]).get
    11 4 (by exact @cc1e3f144c848cce6) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c14d988cc3eda223e : Universal (edge c480d0c1d007d91d5) 20 :=
  by_window ([ca044c28ecec3b82d, c8377a46bf149415b] : List (Rule (edge c480d0c1d007d91d5))).get 20 10 0 (by decide) (by decide)

theorem cbfc57b41f3c6495a : Universal (edge c6e1f50c0c8021f27) 21 :=
  combine_pieces c6e1f50c0c8021f27 c1f2c1115057fd48c cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 11 (by exact @c796c2261561addc8) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

def cf870b4e9ce2f2cbb : Rule (edge c95f389e3dcbdc900) :=
  labelled_rule c95f389e3dcbdc900 cc679e523a5f81fb3 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @cc1e3f144c848cce6) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c011572202b525efb : Universal (edge c635941a09b17e86b) 17 :=
  combine_pieces c635941a09b17e86b c1f2c1115057fd48c ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @c796c2261561addc8) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c664703e3f9d711b2 : Universal (edge c2d5e260b88203d93) 20 :=
  combine_pieces c2d5e260b88203d93 c3cdf1256f769dc1e cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @c840eade1e21e44b9) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

def cff0b378f535ad6ac : Rule (edge ce494e17bbd861b2e) :=
  labelled_rule ce494e17bbd861b2e cdf3b8e2cbfdc73a1 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 3 (by exact @c576e054b4eeed154) (by exact @c23283b870e88006f) (by decide) (by decide)

def cdd216817c9609094 : Rule (edge ce494e17bbd861b2e) :=
  labelled_rule ce494e17bbd861b2e c4781a4657d72e7b6 cf9e694c17eb9d333 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @cd353da34f57eda3e) (by decide) (by decide)

theorem c9a903dc6ed613b63 : Universal (edge cf0c4a0d40ff6b4f4) 15 :=
  combine_pieces cf0c4a0d40ff6b4f4 c3cdf1256f769dc1e ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @c840eade1e21e44b9) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ce17cc90de58af10a : Universal (edge ce42b50fba9edf8a4) 20 :=
  by_window ([c17e07664f877182d, c5225a1629eb7788a] : List (Rule (edge ce42b50fba9edf8a4))).get 20 10 0 (by decide) (by decide)

theorem cf219a87bdf6a8a30 : Universal (edge c67887ef5e16cca23) 13 :=
  combine_pieces c67887ef5e16cca23 c79e88e5ddc9586d8 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @cf7cdf67b292a6e0a) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c347e2379a80ea398 : Universal (edge c5709093be10f1a76) 16 :=
  combine_pieces c5709093be10f1a76 cf9bd04bf4d18aec9 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @c2441f6948b226986) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cc77e6926de520022 : Universal (edge ca3f7b24fd1a9d5ea) 10 :=
  combine_pieces ca3f7b24fd1a9d5ea c79e88e5ddc9586d8 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 3 (by exact @cf7cdf67b292a6e0a) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c5d26c20d5c811ea4 : Universal (edge cdbd14a52eb55284c) 11 :=
  combine_pieces cdbd14a52eb55284c c79e88e5ddc9586d8 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @cf7cdf67b292a6e0a) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c499761b34cac73d2 : Universal (edge cd99b7cc57982d1c7) 20 :=
  by_window ([c91b0149bc32870cf] : List (Rule (edge cd99b7cc57982d1c7))).get 20 0 10 (by decide) (by decide)

theorem c0d5ba8a517fbab03 : Universal (edge c99d961a36c6eb420) 19 :=
  combine_pieces c99d961a36c6eb420 c19ba50e53e0d6502 c6b1cd4ace2d27a7f ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 11 (by exact @c1b974f75c5294c48) (by exact @c16fbc3e4c67d8a26) (by decide) (by decide)

def c8f6e269d3b85935b : Rule (edge c101c4301e13bcf2f) :=
  labelled_rule c101c4301e13bcf2f c506505ea77394bb5 c02359942a7a872c6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cc1c1b5cee8ff769d) (by decide) (by decide)

theorem c78e1958f8b90c3f6 : Universal (edge ccf60ce1774fbfb39) 13 :=
  combine_pieces ccf60ce1774fbfb39 c79e88e5ddc9586d8 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 6 (by exact @cf7cdf67b292a6e0a) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c3f765bcdf84fb5b8 : Rule (edge c4dec772117dcb822) :=
  labelled_rule c4dec772117dcb822 cfb1a74494f0b9e09 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    24 0 (by exact @c39184ffe2b5d63f4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca723653b82883865 : Universal (edge c22d66dc855f3aad5) 18 :=
  combine_pieces c22d66dc855f3aad5 cc6ea79c9a9f521f0 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @ccab9ec5338abdf07) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c4ba4facca94f3dc8 : Universal (edge c590fb2364f67f611) 15 :=
  combine_pieces c590fb2364f67f611 c79e88e5ddc9586d8 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    9 8 (by exact @cf7cdf67b292a6e0a) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def c77795f774f68163c : Rule (edge c5c61ef66b576b492) :=
  labelled_rule c5c61ef66b576b492 c94c48b07caff59dc c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    28 0 (by exact @cf31a4317ec8dc5b7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cffa9622c79cd2cb0 : Rule (edge c353dd986b1952a4e) :=
  labelled_rule c353dd986b1952a4e c22912e3eb475fc71 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c4e1b52536cf617c9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c32b929791d6947d3 : Rule (edge cf46b7c17c8303269) :=
  labelled_rule cf46b7c17c8303269 cea9db716cf6b574e c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @c8f3b4149f69e2b9c) (by exact @c23283b870e88006f) (by decide) (by decide)

def c4a5cfcf7fade3c86 : Rule (edge c39df74e0fe85f246) :=
  labelled_rule c39df74e0fe85f246 cea9db716cf6b574e c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3)]).get
    9 4 (by exact @c8f3b4149f69e2b9c) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c3f810ee80e755358 : Rule (edge c76d190413aca9a2b) :=
  labelled_rule c76d190413aca9a2b cea9db716cf6b574e c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4)]).get
    9 5 (by exact @c8f3b4149f69e2b9c) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cbffd52b76ba90346 : Rule (edge c1cc88ec601289579) :=
  labelled_rule c1cc88ec601289579 cea9db716cf6b574e c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    9 6 (by exact @c8f3b4149f69e2b9c) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c2a22c9a7a84ef32b : Universal (edge c2faba3bb35ebd5a5) 21 :=
  combine_pieces c2faba3bb35ebd5a5 c291de2b366c216b5 c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @c2c7927454ea4500e) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c838ce152fae1dc92 : Universal (edge c41fd0d03040b58ee) 16 :=
  LeafCertificates.relabel c41fd0d03040b58ee c0dc47b0a51091b74 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c0710bf02930b38fc) (by decide)

def c315b8b596ada160d : Rule (edge c2c154d1c8dd9e25d) :=
  labelled_rule c2c154d1c8dd9e25d cea9db716cf6b574e c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    9 7 (by exact @c8f3b4149f69e2b9c) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c7e585907cdbc7df4 : Rule (edge c6d75e09cc569ae0d) :=
  labelled_rule c6d75e09cc569ae0d cf2c4cc467cb0b74c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c4219a6b5c6ba9a0b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc713faae75d2761c : Universal (edge cb07595168dd040da) 9 :=
  LeafCertificates.relabel cb07595168dd040da c37358ff1a3c5152d ([1, 2, 3, 0, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @c746bb6b312ab5ba6) (by decide)

theorem c387177982c0aa9bf : Universal (edge cbdbae170d634071c) 21 :=
  combine_pieces cbdbae170d634071c c824eaafa507dcc57 c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @c0dfd688298517a27) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c67ed3701f8c7fc1a : Universal (edge ced9f05ca79602c51) 16 :=
  LeafCertificates.relabel ced9f05ca79602c51 ce9d2eb2def23d9da ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c2736b6cd93a797b1) (by decide)

theorem c47cdbd7d0458cf87 : Universal (edge c051198d31f39f185) 21 :=
  ScoreSeed.by_scores ([cd431b85381161291, c4f2275c47b8c478b] : List (Rule (edge c051198d31f39f185))).get 21 8 10 (by decide) cb6c8fd2dbd7322eb

theorem cd7c9d2628a38b8d3 : Universal (edge c8dbcdb4297f1d1e6) 24 := by
  intro V _ R law room; exact single cff2692dfe787d97d R law (by change 24≤_; omega)

theorem ce3fad5e988a95137 : Universal (edge ce0f4a88799091d83) 26 := by
  intro V _ R law room; exact single c61d7ca855272e446 R law (by change 26≤_; omega)

theorem c2df5a81c3162506e : Universal (edge c20a10f45453bad03) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c20a10f45453bad03))).get ([cb225bead1b9df9ca] : List (PortOrder.Rule (edge c20a10f45453bad03))).get 28 14 (by decide) (by decide) (by decide)

theorem c252b5a87515b08fa : Universal (edge cfef99481112114c4) 16 :=
  combine_pieces cfef99481112114c4 c19ba50e53e0d6502 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @c1b974f75c5294c48) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

noncomputable def c00f741e3f8e27f11 : PortOrder.Rule (edge cd144061d9712e90b) :=
  PortOrder.labelled cd144061d9712e90b (PortOrder.four 0 14 3 0) (PortOrder.four 0 17 3 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests c506505ea77394bb5 c79e9d7b82c1eb48a c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c79e9d7b82c1eb48a c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c51f5361289bea207) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c9bc3f44769e5be6f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd144061d9712e90b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c79e9d7b82c1eb48a c333a878e83ea8d96 c506505ea77394bb5) p)) (c9bc3f44769e5be6f e.1) (c9bc3f44769e5be6f e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1c71102306e87e86 : Universal (edge c4b0a37798690f464) 18 :=
  combine_pieces c4b0a37798690f464 cc6ea79c9a9f521f0 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @ccab9ec5338abdf07) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def cf1bf0add0529569a : Rule (edge c64b35a2cbb4170d0) :=
  labelled_rule c64b35a2cbb4170d0 c4d11c497a41109f6 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    28 0 (by exact @c9faa635c30fe4dcc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0d30c04e4cd4f338 : Universal (edge c1c278db36156c4b9) 17 :=
  LeafCertificates.relabel c1c278db36156c4b9 c22912e3eb475fc71 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14]).get false (by decide) (by decide) (by exact @c4e1b52536cf617c9) (by decide)

theorem cbd93e0b3f1aedacf : Universal (edge c8543cd10ef8ee438) 18 :=
  combine_pieces c8543cd10ef8ee438 c2bef29ead2d233fe ce9a9fe1773e586bb ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4]).get
    18 8 (by exact @c37da8b26e305f9d3) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

theorem ce6bc872f196329a3 : Universal (edge c89c9541de68494db) 20 :=
  combine_pieces c89c9541de68494db c2bef29ead2d233fe c21d6b4b6e2e72874 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4, .inr 5]).get
    18 10 (by exact @c37da8b26e305f9d3) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

theorem s105r3t0 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 3 0) 36 :=
  SingleCatalog.placed _ c50cbaffc0c293e07 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cb351f725240a8d5c) (by decide)

noncomputable def c46ab815985dbfcfc : PortOrder.Rule (edge c4b578cc9f4ce5668) :=
  PortOrder.labelled c4b578cc9f4ce5668 (PortOrder.four 1 10 0 8) (PortOrder.four 1 18 0 8) (PortOrder.four 11 18 0 19)
    (PortOrder.forests c4781a4657d72e7b6 c2bef29ead2d233fe c506505ea77394bb5 c0ac2352b3caf5ecb) (PortOrder.four_bounds c4781a4657d72e7b6 c2bef29ead2d233fe c506505ea77394bb5 c0ac2352b3caf5ecb (by exact @cd06fbaed28e3fe49) (by exact @c37da8b26e305f9d3) (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b))
    cfddfbee0c174ff7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b578cc9f4ce5668.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c2bef29ead2d233fe c506505ea77394bb5 c0ac2352b3caf5ecb) p)) (cfddfbee0c174ff7f e.1) (cfddfbee0c174ff7f e.2)))=true by decide) e he))
    [(false,true), (false,false), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc1d5386b5ef34363 : PortOrder.Rule (edge c4b578cc9f4ce5668) :=
  PortOrder.labelled c4b578cc9f4ce5668 (PortOrder.four 1 10 0 8) (PortOrder.four 1 18 0 8) (PortOrder.four 19 18 0 18)
    (PortOrder.forests c4781a4657d72e7b6 c2bef29ead2d233fe c506505ea77394bb5 c0ac2352b3caf5ecb) (PortOrder.four_bounds c4781a4657d72e7b6 c2bef29ead2d233fe c506505ea77394bb5 c0ac2352b3caf5ecb (by exact @cd06fbaed28e3fe49) (by exact @c37da8b26e305f9d3) (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b))
    cfddfbee0c174ff7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b578cc9f4ce5668.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c2bef29ead2d233fe c506505ea77394bb5 c0ac2352b3caf5ecb) p)) (cfddfbee0c174ff7f e.1) (cfddfbee0c174ff7f e.2)))=true by decide) e he))
    [(false,true), (true,false), (true,true), (false,false)] (by decide) (by decide) (by decide) (by decide)

theorem cf3a700210a8a7278 : Universal (edge ce9b335364952b9b8) 18 :=
  LeafCertificates.relabel ce9b335364952b9b8 cf2c4cc467cb0b74c ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15]).get false (by decide) (by decide) (by exact @c4219a6b5c6ba9a0b) (by decide)

theorem ccf279d342cc1a417 : Universal (edge c6e0d1b0d2e0b5b17) 19 :=
  LeafCertificates.relabel c6e0d1b0d2e0b5b17 c6031979828048c3d ([1, 11, 12, 13, 14, 0, 6, 7, 8, 9, 2, 3, 4, 5, 10, 15]).get false (by decide) (by decide) (by exact @cb232151f6d2ce0ec) (by decide)

theorem cfd5eb7714aba5924 : Universal (edge c1fccdc0b9a35f7d9) 21 :=
  LeafCertificates.relabel c1fccdc0b9a35f7d9 c708a9566c6774d02 ([1, 11, 12, 13, 14, 0, 6, 7, 8, 9, 2, 3, 4, 5, 10, 15, 16]).get false (by decide) (by decide) (by exact @cdb69ad2bc8bf027c) (by decide)

theorem cabbe1fb01057c37d : Universal (edge c67c6780c5ce72826) 19 :=
  LeafCertificates.relabel c67c6780c5ce72826 c72c8905df6455fc2 ([1, 11, 12, 13, 14, 0, 6, 7, 8, 9, 2, 3, 4, 5, 10, 15]).get false (by decide) (by decide) (by exact @c9b2618bcaba326df) (by decide)

theorem c889388a428aabbc2 : Universal (edge c2bace745ad1049ea) 20 :=
  ScoreSeed.by_scores ([ce257311e7d3d1234, c8af061521596e7c3] : List (Rule (edge c2bace745ad1049ea))).get 20 7 10 (by decide) c4c578831f3d6b579

theorem cd3e8570c9ea8995a : Universal (edge c3985d3a73448cb44) 17 :=
  ScoreSeed.by_scores ([cc3638b52a3f893d0, c6e3ecd50ac1f4770, ce8ffadbe2ffee7e1, c1a0ce8f6e70ae7e7, c1957eac443f9466c] : List (Rule (edge c3985d3a73448cb44))).get 17 8 8 (by decide) ce68eeb7faf0a8185

theorem c735c7ee9663e996a : Universal (edge cc8927eee46669040) 18 :=
  by_window ([c75af381c5aeecae6, ccbc6199212274a93] : List (Rule (edge cc8927eee46669040))).get 18 9 0 (by decide) (by decide)

theorem c71f3c11aefcbcd3f : Universal (edge ce5d950cbcc79f4cf) 19 :=
  by_window ([ce8b0bcf880ab017c, cf9aeb3b0fb2c07c3] : List (Rule (edge ce5d950cbcc79f4cf))).get 19 9 0 (by decide) (by decide)

theorem cc9490f0adb399598 : Universal (edge cc41363786ce8c3c1) 21 :=
  by_window ([c24ebcd5ca8da4a39, c499dcb4cdd8122d4] : List (Rule (edge cc41363786ce8c3c1))).get 21 9 0 (by decide) (by decide)

theorem c4736e10199c4a647 : Universal (edge c369cea030abf2879) 16 :=
  LeafCertificates.relabel c369cea030abf2879 c9a46437df0434cf7 ([5, 6, 7, 8, 9, 0, 2, 1, 3, 4, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c136649e23e3596aa) (by decide)

theorem c2826579165857c31 : Universal (edge c770fcd0edd68677b) 18 :=
  LeafCertificates.relabel c770fcd0edd68677b cdb339c0fd3f78dd6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15]).get false (by decide) (by decide) (by exact @c3fc7f9e805f42713) (by decide)

theorem c4d891f36d1d1ab5b : Universal (edge c387aed174a93e167) 17 :=
  combine_pieces c387aed174a93e167 cca5f3e1c1227d7de c51a0a3267058d98f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 4]).get
    16 7 (by exact @c7ae9343e394677b5) (by exact @c0b33b5b9ce45c7c4) (by decide) (by decide)

theorem c82234b85030c2693 : Universal (edge c3f9a7c5d5538be6b) 18 :=
  by_window ([c95d7723046cf87a8, c1cf67b38105c8065] : List (Rule (edge c3f9a7c5d5538be6b))).get 18 9 0 (by decide) (by decide)

theorem c9c1f06897d517f07 : Universal (edge c6d26b5aad96e8022) 19 :=
  combine_pieces c6d26b5aad96e8022 c431a8a4948110619 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c77dede5e19d83a98) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem cecc254bdd4e4b7c1 : Universal (edge c1b67a21005ab58bd) 20 :=
  by_window ([cabe3106498171bfb, c39d1e38896ecc39f] : List (Rule (edge c1b67a21005ab58bd))).get 20 9 0 (by decide) (by decide)

theorem cb53c9ada43bc1a3e : Universal (edge cd2261e1714772089) 19 :=
  combine_pieces cd2261e1714772089 c00657f1589c3a68e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c314c92dd5491284e) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cbdec16530720a4f9 : Rule (edge cb6e597e953746753) :=
  labelled_rule cb6e597e953746753 c506505ea77394bb5 cf2d9b1ab54d80666 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c986439706fc6429c) (by decide) (by decide)

theorem ca25328c754575b46 : Universal (edge ce2c662283fe86cce) 16 :=
  by_window ([c1b48a1da7ccc8cef, c8b436dffd58ec1d0] : List (Rule (edge ce2c662283fe86cce))).get 16 0 8 (by decide) (by decide)

theorem c3cc6922e8d618e87 : Universal (edge cc0b1c601cf38193e) 19 :=
  LeafCertificates.relabel cc0b1c601cf38193e cb17bdafdc81799c7 ([1, 0, 8, 9, 10, 11, 12, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @cb7ecbcef46db8235) (by decide)

def cff527cea36f1d438 : Rule (edge ce2e373aa10311060) :=
  labelled_rule ce2e373aa10311060 c4781a4657d72e7b6 cc91f25151bd8b848 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c3eb87878fb177f65) (by decide) (by decide)

def cce88ee528d01ba48 : Rule (edge c0755facb572804fa) :=
  labelled_rule c0755facb572804fa c4781a4657d72e7b6 cb10fc2815a0e59ae ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c10d6aa71fd2a1a57) (by decide) (by decide)

def c5053672ebe98296d : Rule (edge c55ba77bde28755d0) :=
  labelled_rule c55ba77bde28755d0 c506505ea77394bb5 c1c6e65b93209186f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cafec81878d48b03a) (by decide) (by decide)

def c3ae1292b842312ea : Rule (edge c5833cd34e58f882a) :=
  labelled_rule c5833cd34e58f882a c4781a4657d72e7b6 c5d6586286b81ae12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @cc7f8d79f45461c73) (by decide) (by decide)

theorem c474456da6612b376 : Universal (edge c4154a6b8cd80eea7) 30 :=
  LeafCertificates.relabel c4154a6b8cd80eea7 c5a6ed46865c19d75 ([9, 1, 2, 0, 13, 14, 15, 3, 4, 5, 6, 7, 8, 10, 11, 12]).get true (by decide) (by decide) (by exact @c75f3ac5cb958dc38) (by decide)

theorem c8ac65205eb8ebfb2 : Universal (edge c65c8f318a33679f6) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c65c8f318a33679f6))).get ([c8dc5a0a48ff3a6ec] : List (PortOrder.Rule (edge c65c8f318a33679f6))).get 32 16 (by decide) (by decide) (by decide)

theorem c8d28b9870ae4df08 : Universal (edge c0c95a66e5d3e1821) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0c95a66e5d3e1821))).get ([c4616786636dc0b86] : List (PortOrder.Rule (edge c0c95a66e5d3e1821))).get 34 17 (by decide) (by decide) (by decide)

theorem ce799642127eafc24 : Universal (edge c4dfb66a099a66137) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4dfb66a099a66137))).get ([cdc3101f8cdea3087] : List (PortOrder.Rule (edge c4dfb66a099a66137))).get 36 18 (by decide) (by decide) (by decide)

theorem cf1028f0903fe4c41 : Universal (edge cca051a654d5b6232) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cca051a654d5b6232))).get ([c4ff0ea22e05e75f5] : List (PortOrder.Rule (edge cca051a654d5b6232))).get 38 19 (by decide) (by decide) (by decide)

theorem cc7551be833ad9838 : Universal (edge c2e4df2e4f801837e) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2e4df2e4f801837e))).get ([cc745832fca5e626e] : List (PortOrder.Rule (edge c2e4df2e4f801837e))).get 40 20 (by decide) (by decide) (by decide)

theorem cc4f305da0d4428e3 : Universal (edge cfd432e821b5ca586) 16 :=
  combine_pieces cfd432e821b5ca586 cca5f3e1c1227d7de c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @c7ae9343e394677b5) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c955c7d7dfd6b8091 : Universal (edge c009fc292f86cd94e) 15 :=
  ScoreSeed.by_scores ([cc6325fd7ba48397f, c3e6f8a401808bff5, c20611f5e9ca88128, cf7e23be90d4dd13b] : List (Rule (edge c009fc292f86cd94e))).get 15 6 7 (by decide) cc81c1b4cf5106eca

theorem c77f2cc9dbcb96199 : Universal (edge c70410c251e0f8a57) 16 :=
  by_window ([c1e6141876e72ea54, c5faf3ec8de95c4db, cd834ef16c1a51fbc] : List (Rule (edge c70410c251e0f8a57))).get 16 0 8 (by decide) (by decide)

def c31d3b58ac3ee8e62 : Rule (edge c7e5217d42cbeb85a) :=
  labelled_rule c7e5217d42cbeb85a c83f49d3bde6940f5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c52cb644ea9b5235f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2d6946cea387d6d3 : Universal (edge ce0e39ea745f2583f) 16 :=
  by_window ([c0b346d635fba3dc0, c054cd9295888e3bf, c5efb8d76faaed987] : List (Rule (edge ce0e39ea745f2583f))).get 16 0 8 (by decide) (by decide)

def c7ffeda18e1fe2cfd : Rule (edge c79f1ce3d39a5e62d) :=
  labelled_rule c79f1ce3d39a5e62d c4781a4657d72e7b6 ccc02b9a42db07bc7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c7e318e7c43a8e1f1) (by decide) (by decide)

def c4114484c35873b4b : Rule (edge c79f1ce3d39a5e62d) :=
  labelled_rule c79f1ce3d39a5e62d c506505ea77394bb5 c5e6cca69b8c2ee54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9326ef7a713f3922) (by decide) (by decide)

def c278a42f1ba51d056 : Rule (edge c74fa1f5587404f1d) :=
  labelled_rule c74fa1f5587404f1d cd0847ae9390c13a9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c1658baa469a39c15) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4379643bd3a87271 : Rule (edge ce1ae90dac44cac4f) :=
  labelled_rule ce1ae90dac44cac4f c04b17266a9a00f29 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @ccba69370d7abf5ae) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb3c8fcd5080e2523 : Rule (edge ce1d5adcca912e2b0) :=
  labelled_rule ce1d5adcca912e2b0 cf7d95880d2df124d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @c46d9d45dbea50c32) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7a0a22d4ffd8ee21 : Rule (edge c8d33bc78bad603c4) :=
  labelled_rule c8d33bc78bad603c4 c4781a4657d72e7b6 cd99505026b9f70c0 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c865e6f7c932350ea) (by decide) (by decide)

def c83f3e297da0cec50 : Rule (edge ca666ebf84db14ac6) :=
  labelled_rule ca666ebf84db14ac6 c506505ea77394bb5 c1b2a4d35a592516b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c673a7008a1995e50) (by decide) (by decide)

def c4e47f6a923da7cf9 : Rule (edge cbfc3f1bddae544a2) :=
  labelled_rule cbfc3f1bddae544a2 c506505ea77394bb5 cc4729e743d2121b5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ca60f09d6c6fbb627) (by decide) (by decide)

def c67408e07cdd56fab : Rule (edge c2bc6ece51c81baa3) :=
  labelled_rule c2bc6ece51c81baa3 c2815d47007215fe5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @cf0c76d2ca4b65c54) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca014efdb842c8dec : Universal (edge c7a446b2808bee893) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7a446b2808bee893))).get ([c512ab89b779944b0, cba79576ea17400e1, c20a0e1eecd1fb900] : List (PortOrder.Rule (edge c7a446b2808bee893))).get 33 16 (by decide) (by decide) (by decide)

def c6bb9e747f2445d5c : Rule (edge c1215f12d7e6237c4) :=
  labelled_rule c1215f12d7e6237c4 c4781a4657d72e7b6 c6afb3779b00651c4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @cc0452b9e9fd5e9ad) (by decide) (by decide)

theorem c1177272ed99e17de : Universal (edge ceccf31fc2e66f594) 16 :=
  combine_pieces ceccf31fc2e66f594 c9eeaf250954396d9 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @c721f08b33b38d4e3) (by exact @c23283b870e88006f) (by decide) (by decide)

def c1e4df842acf861a6 : Rule (edge c4379218e37cd0065) :=
  labelled_rule c4379218e37cd0065 c4781a4657d72e7b6 ca6138f0617e3dd7c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c4a61bf89e8967360) (by decide) (by decide)

theorem c6fed124284bd7e3a : Universal (edge c087a02cf4afb4496) 24 := by
  intro V _ R law room; exact single cadc13cd8d464a6c0 R law (by change 24≤_; omega)

theorem c925c4e65c40a6d22 : Universal (edge ce9fe6a5d8fd1279f) 26 := by
  intro V _ R law room; exact single ce2998664d3d6fa94 R law (by change 26≤_; omega)

theorem c5547a18f487bd2bf : Universal (edge c99cac6e26767ac8f) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c99cac6e26767ac8f))).get ([c42ff453911590984] : List (PortOrder.Rule (edge c99cac6e26767ac8f))).get 28 14 (by decide) (by decide) (by decide)

theorem c45b2b178db3d6eeb : Universal (edge c94f58f0fd47d52f5) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c94f58f0fd47d52f5))).get ([c8f893ab7268cd41c] : List (PortOrder.Rule (edge c94f58f0fd47d52f5))).get 30 15 (by decide) (by decide) (by decide)

theorem ce290363b8f3ea83c : Universal (edge c0ee42373da90c211) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0ee42373da90c211))).get ([cd3c5e75e574006b2] : List (PortOrder.Rule (edge c0ee42373da90c211))).get 32 16 (by decide) (by decide) (by decide)

theorem cf6f39e5b9c5f96b4 : Universal (edge c9e62fac294d61ae4) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9e62fac294d61ae4))).get ([c964b5b292c148546] : List (PortOrder.Rule (edge c9e62fac294d61ae4))).get 34 17 (by decide) (by decide) (by decide)

theorem cca4c4d09b97122b3 : Universal (edge c0ba24fdb75d38efd) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0ba24fdb75d38efd))).get ([c56b35fb2418b8443] : List (PortOrder.Rule (edge c0ba24fdb75d38efd))).get 36 18 (by decide) (by decide) (by decide)

theorem c6da8b982284fb714 : Universal (edge c9ae020883373e0ac) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9ae020883373e0ac))).get ([c50c87862552c3392] : List (PortOrder.Rule (edge c9ae020883373e0ac))).get 38 19 (by decide) (by decide) (by decide)

theorem c8a5d1fe9ad5ae93b : Universal (edge c45953c3e1b85ac78) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c45953c3e1b85ac78))).get ([cac1ac53be1194626] : List (PortOrder.Rule (edge c45953c3e1b85ac78))).get 40 20 (by decide) (by decide) (by decide)

theorem c36985ced44d95588 : Universal (edge c8699e381aa10263f) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8699e381aa10263f))).get ([c227517e9ea3e8041] : List (PortOrder.Rule (edge c8699e381aa10263f))).get 42 21 (by decide) (by decide) (by decide)

theorem c84ad4a83a4370cd5 : Universal (edge c002d60b1115d3a06) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c002d60b1115d3a06))).get ([c71b4e3dd9df5e030, cabbd35a7a2e79435] : List (PortOrder.Rule (edge c002d60b1115d3a06))).get 29 14 (by decide) (by decide) (by decide)

theorem cb8b4322b1cce1a8f : Universal (edge c56b1f2edccfb1d04) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c56b1f2edccfb1d04))).get ([cffb4aae9404ea685, cbfd2d7fd00aadb08] : List (PortOrder.Rule (edge c56b1f2edccfb1d04))).get 31 15 (by decide) (by decide) (by decide)

theorem c6152e6d1e81dba80 : Universal (edge c08785ec0955e7eee) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c08785ec0955e7eee))).get ([c72f8f4a8d0391748, c7f18fe48ac0f0a2a] : List (PortOrder.Rule (edge c08785ec0955e7eee))).get 33 16 (by decide) (by decide) (by decide)

theorem cc182c003351dca54 : Universal (edge cc240c2b2b6c03fc8) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc240c2b2b6c03fc8))).get ([ca07fc17f7f2ff9e5, c4a6a8864711b7a95] : List (PortOrder.Rule (edge cc240c2b2b6c03fc8))).get 35 17 (by decide) (by decide) (by decide)

theorem cc1e6370ce9ab2a48 : Universal (edge c4f8d4a615130f054) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4f8d4a615130f054))).get ([c17c3944f23f96892, c135676674d0c0847] : List (PortOrder.Rule (edge c4f8d4a615130f054))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c61a530169a092035 : PortOrder.Rule (edge cc528ee59d9f0f81c) :=
  PortOrder.labelled cc528ee59d9f0f81c (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c40c44c13335fc8e3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c40c44c13335fc8e3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c86f858be086b2a0c) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc528ee59d9f0f81c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c40c44c13335fc8e3 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c597b9c4ad7996b62 : Universal (edge c2b0eff43ec40f6e4) 18 :=
  combine_pieces c2b0eff43ec40f6e4 c45ed36c5632d92ae cdaba38eb5d5c1354 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @c19b8117560ea3f80) (by exact @c36b0a0bd9ff19c9c) (by decide) (by decide)

theorem c32f68dcb6ac29795 : Universal (edge cd55ccfc31c7666bf) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd55ccfc31c7666bf))).get ([c9bd9aa54fb8bbf28, c274047b012ec9e55] : List (PortOrder.Rule (edge cd55ccfc31c7666bf))).get 31 15 (by decide) (by decide) (by decide)

theorem c5a7e085b192289b5 : Universal (edge c395b8369bd472670) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c395b8369bd472670))).get ([cdf3669fd55d1b2fe, cec83dcc3fa817d9c] : List (PortOrder.Rule (edge c395b8369bd472670))).get 33 16 (by decide) (by decide) (by decide)

theorem c0361358de4662e7d : Universal (edge cc1709b1cd63556fc) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc1709b1cd63556fc))).get ([cb91006f861a1fba8, ca067883ff33e5f56] : List (PortOrder.Rule (edge cc1709b1cd63556fc))).get 35 17 (by decide) (by decide) (by decide)

theorem c00afbf236bf593bd : Universal (edge c6db6545016401826) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6db6545016401826))).get ([c6c14b8eb0f5d8976, c0bc390f1e8bfd586] : List (PortOrder.Rule (edge c6db6545016401826))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def cde563fff9fb16c34 : PortOrder.Rule (edge c64c9ce40724b0a50) :=
  PortOrder.labelled c64c9ce40724b0a50 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca5707fafa22e5df1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca5707fafa22e5df1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6d89091bc536027e) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c64c9ce40724b0a50.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca5707fafa22e5df1 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c95af9d833383810f : Universal (edge c16f162719eb3ad1d) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c16f162719eb3ad1d))).get ([cd60adea329eb0c78, c026e5fd77ce56769] : List (PortOrder.Rule (edge c16f162719eb3ad1d))).get 33 16 (by decide) (by decide) (by decide)

theorem cf202fd838cb87114 : Universal (edge c4e0e66791c221734) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4e0e66791c221734))).get ([c27207f37af0f1168, c459ff2e7f6a64e63] : List (PortOrder.Rule (edge c4e0e66791c221734))).get 35 17 (by decide) (by decide) (by decide)

theorem c5ba210e6923b31b8 : Universal (edge cc8ad2cc7a254e9ef) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc8ad2cc7a254e9ef))).get ([c8811a69ee692e33d, cb0bb8db23746920c] : List (PortOrder.Rule (edge cc8ad2cc7a254e9ef))).get 37 18 (by decide) (by decide) (by decide)

theorem c672f6cd63f742ecd : Universal (edge cc3d85b48f876ee39) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc3d85b48f876ee39))).get ([c6ae968a46fffdad9, c3d2482bd7bc2e07a] : List (PortOrder.Rule (edge cc3d85b48f876ee39))).get 35 17 (by decide) (by decide) (by decide)

theorem cf439b9380e7299ed : Universal (edge c49484f6c3f007880) 12 :=
  combine_pieces c49484f6c3f007880 c6e1d40dd8538b2d3 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @c5c8d87e1077131ab) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c4f36430b669c1ba9 : Universal (edge c20205acaf6c990e4) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c20205acaf6c990e4))).get ([c14b35c27ce6ff7d6] : List (PortOrder.Rule (edge c20205acaf6c990e4))).get 28 14 (by decide) (by decide) (by decide)

theorem cb5471ecfae46ca7c : Universal (edge ca2702e54a22874d7) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca2702e54a22874d7))).get ([cc2b3a4e33870a69b] : List (PortOrder.Rule (edge ca2702e54a22874d7))).get 32 16 (by decide) (by decide) (by decide)

theorem c2e3d3b74d08aa591 : Universal (edge c302fbea7c1c413bd) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c302fbea7c1c413bd))).get ([cc65b92725517bd8e] : List (PortOrder.Rule (edge c302fbea7c1c413bd))).get 34 17 (by decide) (by decide) (by decide)

theorem c704933b4ab8e0aa6 : Universal (edge c6591025ce125da1c) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6591025ce125da1c))).get ([cfa0f343707398d15] : List (PortOrder.Rule (edge c6591025ce125da1c))).get 36 18 (by decide) (by decide) (by decide)

theorem caa7c7488f9b65ddf : Universal (edge cec1b20fddc03b9c1) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cec1b20fddc03b9c1))).get ([c2b9e3321374ac761] : List (PortOrder.Rule (edge cec1b20fddc03b9c1))).get 38 19 (by decide) (by decide) (by decide)

def cc2ec48b697cf65f7 : Rule (edge c27eefc3ff07de0e9) :=
  labelled_rule c27eefc3ff07de0e9 c75df992ec745a457 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c9946185ef961bd66) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6bddd1355acef597 : Rule (edge cc0744dfb9e2da98f) :=
  labelled_rule cc0744dfb9e2da98f c1b5967109a7ad1fe c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c40077e40ea44c928) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5314b36d2b1c9c38 : Rule (edge c98be5625177f7c7d) :=
  labelled_rule c98be5625177f7c7d cbcb7ee51f5e506fd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cdd9d78bdb6c9b597) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0249ce7cc894dd79 : Universal (edge cdf16c207309b8371) 20 :=
  LeafCertificates.relabel cdf16c207309b8371 c981b26b197caf4e9 ([6, 5, 7, 8, 10, 9, 11, 1, 2, 3, 4, 12, 0, 13, 14, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @cd68caf805ac964d0) (by decide)

def cd3a7d065d2b8a88a : Rule (edge c18d4cf7f086e720d) :=
  labelled_rule c18d4cf7f086e720d c8fc51f7eb37c7936 c6e1d40dd8538b2d3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @c5c8d87e1077131ab) (by decide) (by decide)

theorem c5c6f67bbd9bc8115 : Universal (edge cabe88978e7b0acd4) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cabe88978e7b0acd4))).get ([cf7e58d845454df5b, c3b408e8d8b93f898, c4ae9fd2d6de423f7] : List (PortOrder.Rule (edge cabe88978e7b0acd4))).get 31 15 (by decide) (by decide) (by decide)

theorem cfc7ec484345ebfeb : Universal (edge cf42a83503839e6db) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf42a83503839e6db))).get ([c9c21d4aa28babae1, ccf8c9e4bd8590d1a, c63b3d85731392b80] : List (PortOrder.Rule (edge cf42a83503839e6db))).get 33 16 (by decide) (by decide) (by decide)

theorem ca7d016159d4d6ed3 : Universal (edge c559dd1da36ac13c9) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c559dd1da36ac13c9))).get ([cbbaa4721fb5d775b, cf2ed20f7fe2357e2, ce4dee496bcc447e9] : List (PortOrder.Rule (edge c559dd1da36ac13c9))).get 35 17 (by decide) (by decide) (by decide)

theorem c4713a21ede1d2186 : Universal (edge c4142b01ac150c625) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4142b01ac150c625))).get ([cdb1ae4ac08b4a5f9, c00ca426b11761e83, c0d7d2d93a731b43d] : List (PortOrder.Rule (edge c4142b01ac150c625))).get 33 16 (by decide) (by decide) (by decide)

theorem ce58f5ce0670e50f5 : Universal (edge ce28ea31201928f2f) 24 := by
  intro V _ R law room; exact single c830cd72e306168b9 R law (by change 24≤_; omega)

theorem c00420e958f9d7f69 : Universal (edge cae3e1683a18cdc5e) 26 := by
  intro V _ R law room; exact single cf1b00f9bb782f735 R law (by change 26≤_; omega)

theorem c03d60fedc66be420 : Universal (edge cf938062c51a7ef17) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf938062c51a7ef17))).get ([c7b8b76addcd16abe] : List (PortOrder.Rule (edge cf938062c51a7ef17))).get 28 14 (by decide) (by decide) (by decide)

theorem cbea6b802df2e5f7c : Universal (edge cb82bec9dae1edb59) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb82bec9dae1edb59))).get ([c15f9900abcfc010d] : List (PortOrder.Rule (edge cb82bec9dae1edb59))).get 30 15 (by decide) (by decide) (by decide)

theorem cc15f240893899577 : Universal (edge c00c65e0261e2ef58) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c00c65e0261e2ef58))).get ([cd8029e6ff36cdeca] : List (PortOrder.Rule (edge c00c65e0261e2ef58))).get 32 16 (by decide) (by decide) (by decide)

theorem c6f133cda83035581 : Universal (edge cd82d521435d21dcb) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd82d521435d21dcb))).get ([cd0637172685fb2c9] : List (PortOrder.Rule (edge cd82d521435d21dcb))).get 34 17 (by decide) (by decide) (by decide)

theorem c3ede62618dd2d035 : Universal (edge c0d243a149c99502b) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0d243a149c99502b))).get ([ced158cb9fd95024f] : List (PortOrder.Rule (edge c0d243a149c99502b))).get 36 18 (by decide) (by decide) (by decide)

theorem cf1c9d26e78f28605 : Universal (edge cda5b97942b40c792) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cda5b97942b40c792))).get ([c3ad293bb3d1c6a27] : List (PortOrder.Rule (edge cda5b97942b40c792))).get 38 19 (by decide) (by decide) (by decide)

theorem c81a790a4a695089c : Universal (edge c92ed2cf522ad4301) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c92ed2cf522ad4301))).get ([cf9af7dd175b8d8c7] : List (PortOrder.Rule (edge c92ed2cf522ad4301))).get 40 20 (by decide) (by decide) (by decide)

theorem c6d21a55abdd740e0 : Universal (edge ce96243a0f2a7a978) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce96243a0f2a7a978))).get ([ce88326bb276ad4fd] : List (PortOrder.Rule (edge ce96243a0f2a7a978))).get 42 21 (by decide) (by decide) (by decide)

theorem cea996432039f6648 : Universal (edge c41a1000158cb117f) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c41a1000158cb117f))).get ([cfd6cbf558a235d05, c80ae7a2c643af73c] : List (PortOrder.Rule (edge c41a1000158cb117f))).get 29 14 (by decide) (by decide) (by decide)

theorem c1be55f1c983f620f : Universal (edge ceaa92294f6ec9eb2) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge ceaa92294f6ec9eb2))).get ([cb05e64facbf1417e, cca351ff085c71509] : List (PortOrder.Rule (edge ceaa92294f6ec9eb2))).get 31 15 (by decide) (by decide) (by decide)

theorem c22e1685bf384cdf0 : Universal (edge c454bfccc3e1a2cd5) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c454bfccc3e1a2cd5))).get ([cf82b0a2412b7b99f, cc67b4d3c5a35017f] : List (PortOrder.Rule (edge c454bfccc3e1a2cd5))).get 33 16 (by decide) (by decide) (by decide)

theorem c2ea0cabdd8941ba8 : Universal (edge ca1dcc66d97d17094) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca1dcc66d97d17094))).get ([cfa1a99afee7d2a92, cc4586c550318d2f4] : List (PortOrder.Rule (edge ca1dcc66d97d17094))).get 35 17 (by decide) (by decide) (by decide)

theorem c0f8731a852373e77 : Universal (edge ca60946e441ab857f) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca60946e441ab857f))).get ([c669cd5df3ee6d7db, c4d1b2e0310562c82] : List (PortOrder.Rule (edge ca60946e441ab857f))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def cebcabbe36e12a666 : PortOrder.Rule (edge cecc49bcb97c55969) :=
  PortOrder.labelled cecc49bcb97c55969 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4f71e03f30256f26 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4f71e03f30256f26 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c8212f32f8e3d0732) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cecc49bcb97c55969.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4f71e03f30256f26 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd453348355f6040f : Universal (edge cb4b3078ae56c1c2d) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb4b3078ae56c1c2d))).get ([c629a2e7254362739, c3e3280ce15c684e3] : List (PortOrder.Rule (edge cb4b3078ae56c1c2d))).get 31 15 (by decide) (by decide) (by decide)

theorem c07e645949e6576aa : Universal (edge c7d7a0ddead0f4cb1) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7d7a0ddead0f4cb1))).get ([cc5bcc7ecdcc40604, cdf887a4d63519a5e] : List (PortOrder.Rule (edge c7d7a0ddead0f4cb1))).get 33 16 (by decide) (by decide) (by decide)

theorem cba28c05289b7713c : Universal (edge cd58f702047278011) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd58f702047278011))).get ([cd5259bf923bc1a3a, cbb85e58349962704] : List (PortOrder.Rule (edge cd58f702047278011))).get 35 17 (by decide) (by decide) (by decide)

theorem cd25d7890550aa4cb : Universal (edge cb3dcbd5715825b66) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb3dcbd5715825b66))).get ([ca6e57c3e1bcdee10, c8331bccc6b4ecff5] : List (PortOrder.Rule (edge cb3dcbd5715825b66))).get 37 18 (by decide) (by decide) (by decide)

theorem cf48c16bbe24c851a : Universal (edge c9ef2482f3e957ffb) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9ef2482f3e957ffb))).get ([c578b6459fe4cdf52, cb22254f899cb36ef] : List (PortOrder.Rule (edge c9ef2482f3e957ffb))).get 33 16 (by decide) (by decide) (by decide)

theorem c00290850ad0e1030 : Universal (edge cd94f5ff24ab63e79) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd94f5ff24ab63e79))).get ([cff34066619eb3c08, c2f9dc62ef41ba8c9] : List (PortOrder.Rule (edge cd94f5ff24ab63e79))).get 35 17 (by decide) (by decide) (by decide)

theorem c051a6ec05822ba8a : Universal (edge c39a4a5434a810ec0) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c39a4a5434a810ec0))).get ([c58def00c0c1a5fd2, c9ff6bdd0e594d5c9] : List (PortOrder.Rule (edge c39a4a5434a810ec0))).get 37 18 (by decide) (by decide) (by decide)

theorem cadc8768046cabf44 : Universal (edge c3d7c243d0b4c2566) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3d7c243d0b4c2566))).get ([cbaf4e8e37321a7e7, ca64849c9715d3ade] : List (PortOrder.Rule (edge c3d7c243d0b4c2566))).get 35 17 (by decide) (by decide) (by decide)

theorem cc3ccc5233f850896 : Universal (edge c7227072d43cd1b54) 20 :=
  ScoreSeed.by_scores ([cd8c9414401bd0ca6, c5d64840a08ca735c] : List (Rule (edge c7227072d43cd1b54))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge c7227072d43cd1b54) (E:=edge cdb030e0d1ea0b2e2) (by decide) ca1d623c683162928 (by decide))

theorem ca8b9f118f274d588 : Universal (edge c9c780cecd53f4f52) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9c780cecd53f4f52))).get ([cbfd67bd91463809d] : List (PortOrder.Rule (edge c9c780cecd53f4f52))).get 28 14 (by decide) (by decide) (by decide)

theorem c6e4429508f92a153 : Universal (edge ce1dbdcb21049f1c7) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce1dbdcb21049f1c7))).get ([c620ab0d48bf93307] : List (PortOrder.Rule (edge ce1dbdcb21049f1c7))).get 32 16 (by decide) (by decide) (by decide)

theorem cb851f804826ec53d : Universal (edge cfd4c571c90058bba) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfd4c571c90058bba))).get ([c47a86b44c4e71c99] : List (PortOrder.Rule (edge cfd4c571c90058bba))).get 34 17 (by decide) (by decide) (by decide)

theorem c03424ed239e3eab8 : Universal (edge ceea13ce4c63ef0d2) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge ceea13ce4c63ef0d2))).get ([c13845900fe077179] : List (PortOrder.Rule (edge ceea13ce4c63ef0d2))).get 36 18 (by decide) (by decide) (by decide)

theorem c4ac6274f8236cff1 : Universal (edge c4b9acc1d2896a308) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4b9acc1d2896a308))).get ([cf57dbf60d5ed04eb] : List (PortOrder.Rule (edge c4b9acc1d2896a308))).get 38 19 (by decide) (by decide) (by decide)

theorem c697ddfa5ba7b266f : Universal (edge c954e685aae5d5e2e) 17 :=
  LeafCertificates.relabel c954e685aae5d5e2e c4b264a56d3c92b90 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15]).get false (by decide) (by decide) (by exact @cf3249927a34b4fac) (by decide)

theorem c1e0de66f5f97b2d4 : Universal (edge c7f2f4eedec5e40c4) 17 :=
  LeafCertificates.relabel c7f2f4eedec5e40c4 c94a32a1f616cabde ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cbd4eb5e3bb324054) (by decide)

theorem c66508b2582934ce7 : Universal (edge c9bcb503c3fd728f4) 18 :=
  LeafCertificates.relabel c9bcb503c3fd728f4 c614f91938b18e7b8 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16]).get false (by decide) (by decide) (by exact @c6eb8fc974df0da7c) (by decide)

theorem c2cddb109455c2694 : Universal (edge c15b40da4115fd73b) 19 :=
  LeafCertificates.relabel c15b40da4115fd73b cb46239f4b72304b2 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8ae5dc1164a43b04) (by decide)

theorem cf4ba2da87b8766d6 : Universal (edge c9678b94c045c1ea3) 20 :=
  LeafCertificates.relabel c9678b94c045c1ea3 ce4065bc6f629fa01 ([0, 12, 13, 14, 10, 9, 11, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @cea97f5a39edba53c) (by decide)

theorem c0e5e9e4da3b21213 : Universal (edge cd3eebc1e3aac427b) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd3eebc1e3aac427b))).get ([c4cafccb04f5076af, c11098d275749d42c, ca61ca9c5fcf5ec0e] : List (PortOrder.Rule (edge cd3eebc1e3aac427b))).get 31 15 (by decide) (by decide) (by decide)

theorem ca12e6fe520430f81 : Universal (edge c71cb187d940cae8b) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c71cb187d940cae8b))).get ([c2e87f48cf4d24c70, c59c99e560b3be4c2, cca419cb0066849d5] : List (PortOrder.Rule (edge c71cb187d940cae8b))).get 33 16 (by decide) (by decide) (by decide)

theorem ce0b0b560110c0a76 : Universal (edge c3c8c841f33b95701) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3c8c841f33b95701))).get ([cd6db1de6dd00c971, cf3f16ec7cba0d1ea, c0b4ed9efcf53c771] : List (PortOrder.Rule (edge c3c8c841f33b95701))).get 35 17 (by decide) (by decide) (by decide)

theorem c77ad7f775fa51d8e : Universal (edge c34c3a4e7a0ef2933) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c34c3a4e7a0ef2933))).get ([c9c6b900194a2f6dd, c184217b7289ae1d4, cdbc86ef8d51adf37] : List (PortOrder.Rule (edge c34c3a4e7a0ef2933))).get 33 16 (by decide) (by decide) (by decide)

theorem c0a7b699ebf0242c1 : Universal (edge c6a350c3e5cfe87e2) 24 := by
  intro V _ R law room; exact single c3c56fd52fc88a409 R law (by change 24≤_; omega)

theorem c51aefa4ea9978c93 : Universal (edge c90d3c0c656595555) 26 := by
  intro V _ R law room; exact single c1484361f875ddb68 R law (by change 26≤_; omega)

theorem c4c09d90c4df6c873 : Universal (edge c4518e2b6c00ca9eb) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4518e2b6c00ca9eb))).get ([cb7f6199755f984ce] : List (PortOrder.Rule (edge c4518e2b6c00ca9eb))).get 28 14 (by decide) (by decide) (by decide)

theorem c2fbf222136c4038b : Universal (edge c293fb8429b6f386a) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c293fb8429b6f386a))).get ([c8f4bfdadea328eed] : List (PortOrder.Rule (edge c293fb8429b6f386a))).get 30 15 (by decide) (by decide) (by decide)

theorem cdef6075c4c7a6161 : Universal (edge cc3cf2ba6198cd948) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc3cf2ba6198cd948))).get ([c7f0063872884bf30] : List (PortOrder.Rule (edge cc3cf2ba6198cd948))).get 32 16 (by decide) (by decide) (by decide)

theorem c8354189fca67db96 : Universal (edge c8fc027025e3ddebe) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8fc027025e3ddebe))).get ([c9762e9d36904e7d4] : List (PortOrder.Rule (edge c8fc027025e3ddebe))).get 34 17 (by decide) (by decide) (by decide)

theorem cf71430760dfa4e1b : Universal (edge cdd6ab113fb6047b4) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdd6ab113fb6047b4))).get ([cd36d4cb75392a380] : List (PortOrder.Rule (edge cdd6ab113fb6047b4))).get 36 18 (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

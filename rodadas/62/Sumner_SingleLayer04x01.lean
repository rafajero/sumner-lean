import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def c9ff6e435b3251920 : PortOrder.Rule (edge c79752645f0b8ba09) :=
  PortOrder.labelled c79752645f0b8ba09 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c1570293770b20007 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    cd32dc2d6952a758a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79752645f0b8ba09.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) p)) (cd32dc2d6952a758a e.1) (cd32dc2d6952a758a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced710b6d08a7a0c3 : PortOrder.Rule (edge ca0b285e781984d6a) :=
  PortOrder.labelled ca0b285e781984d6a (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c1570293770b20007 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c19aacdc9d0f3e3f5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca0b285e781984d6a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c1570293770b20007 c506505ea77394bb5) p)) (c19aacdc9d0f3e3f5 e.1) (c19aacdc9d0f3e3f5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c82a4b96cdbdc4284 : PortOrder.Rule (edge c642de4ea65344696) :=
  PortOrder.labelled c642de4ea65344696 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c869bb6d8523f977c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c869bb6d8523f977c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c41894e1dc85050ad) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c642de4ea65344696.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c869bb6d8523f977c c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c668890937e52e0af : PortOrder.Rule (edge c642de4ea65344696) :=
  PortOrder.labelled c642de4ea65344696 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c1570293770b20007 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c1570293770b20007 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c52bac01ca2205015) (by exact @c7227043c9b76d235))
    c1a594600376af954 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c642de4ea65344696.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c1570293770b20007 c506505ea77394bb5) p)) (c1a594600376af954 e.1) (c1a594600376af954 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c9d2ad27a0e8494a6 : Rule (edge c1ee757ea4eb6cbf4) :=
  labelled_rule c1ee757ea4eb6cbf4 c3384ef1ce9de602e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c439596c2f7b87480 : Universal (edge c90a498eed65ab902) 13 :=
  combine_pieces c90a498eed65ab902 c9f1879454bdb92f5 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    13 4 (by exact @c4b195888819b8386) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cd7b0a9f22d4277ad : Rule (edge cd65a06c0c65bc0dc) :=
  labelled_rule cd65a06c0c65bc0dc ce570cb3b20bf621e c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c6299454c4dab6c59) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c44b5307369aae5f3 : Rule (edge c7ab2c7a34dc16310) :=
  labelled_rule c7ab2c7a34dc16310 c8c3858f3eae2fa92 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c6289899f4df2e802) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ce1ddd27f770555ac : PortOrder.Rule (edge c6b5f2c0fda9374b4) :=
  PortOrder.labelled c6b5f2c0fda9374b4 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6b5f2c0fda9374b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7e1952c8b64376f5 : PortOrder.Rule (edge c6790d2dae3defd2b) :=
  PortOrder.labelled c6790d2dae3defd2b (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6790d2dae3defd2b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3384ef1ce9de602e c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd39d9ef2820ad9cc : PortOrder.Rule (edge c59267eb382d6af66) :=
  PortOrder.labelled c59267eb382d6af66 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c59267eb382d6af66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c3384ef1ce9de602e c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c65975db9baccbca7 : PortOrder.Rule (edge c9ec200029b1ee7f6) :=
  PortOrder.labelled c9ec200029b1ee7f6 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ec200029b1ee7f6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c3384ef1ce9de602e c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cde603fd048961952 : PortOrder.Rule (edge c75c79adcd764a70f) :=
  PortOrder.labelled c75c79adcd764a70f (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c75c79adcd764a70f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c3384ef1ce9de602e c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccdb52990dbf36883 : PortOrder.Rule (edge c585cc591a8ddab39) :=
  PortOrder.labelled c585cc591a8ddab39 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c585cc591a8ddab39.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c3384ef1ce9de602e c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cad2fb64964e2b01d : PortOrder.Rule (edge c3a9c20a49a3f8785) :=
  PortOrder.labelled c3a9c20a49a3f8785 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c3384ef1ce9de602e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3a9c20a49a3f8785.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c3384ef1ce9de602e c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c84f4c5085ec6886d : PortOrder.Rule (edge cdded49ff8987272c) :=
  PortOrder.labelled cdded49ff8987272c (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdded49ff8987272c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c375015d8b8b3ef09 : PortOrder.Rule (edge cdded49ff8987272c) :=
  PortOrder.labelled cdded49ff8987272c (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdded49ff8987272c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6c61e6f50a3c6073 : PortOrder.Rule (edge c3c12307c1818cfa5) :=
  PortOrder.labelled c3c12307c1818cfa5 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd660af138769066e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd660af138769066e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c11faf13cc8c136e6) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c12307c1818cfa5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd660af138769066e c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1c4185e0d5096fd1 : PortOrder.Rule (edge c3c12307c1818cfa5) :=
  PortOrder.labelled c3c12307c1818cfa5 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c359873a4c135748c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c12307c1818cfa5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) p)) (c359873a4c135748c e.1) (c359873a4c135748c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbf7cc2851d783eec : PortOrder.Rule (edge ca94ad8ba230aa308) :=
  PortOrder.labelled ca94ad8ba230aa308 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7e8d4065d28622f1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7e8d4065d28622f1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf3a64d7cbfab9c08) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca94ad8ba230aa308.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7e8d4065d28622f1 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c325ec84a0526aabd : PortOrder.Rule (edge ca94ad8ba230aa308) :=
  PortOrder.labelled ca94ad8ba230aa308 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c37acdaefb315426a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca94ad8ba230aa308.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) p)) (c37acdaefb315426a e.1) (c37acdaefb315426a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccdb05b0b8b2c4314 : PortOrder.Rule (edge c340a592a89e0609c) :=
  PortOrder.labelled c340a592a89e0609c (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6a04acb8344a1cd2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c6a04acb8344a1cd2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9a1a6a86d0f600f7) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c340a592a89e0609c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6a04acb8344a1cd2 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c82c1759fe86fd900 : PortOrder.Rule (edge c340a592a89e0609c) :=
  PortOrder.labelled c340a592a89e0609c (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c27fdfe6dc3d74611 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c340a592a89e0609c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) p)) (c27fdfe6dc3d74611 e.1) (c27fdfe6dc3d74611 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c390b36ab2e2fdf33 : PortOrder.Rule (edge cce0837e41c27f046) :=
  PortOrder.labelled cce0837e41c27f046 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9383bf949156906d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9383bf949156906d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c615fae2470dc7a1c) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cce0837e41c27f046.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9383bf949156906d c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5b9903434c3738b3 : PortOrder.Rule (edge cce0837e41c27f046) :=
  PortOrder.labelled cce0837e41c27f046 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c1595ab535598e004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cce0837e41c27f046.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) p)) (c1595ab535598e004 e.1) (c1595ab535598e004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3424f7a892ea3735 : PortOrder.Rule (edge c5cba3cfdd4f02e8e) :=
  PortOrder.labelled c5cba3cfdd4f02e8e (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdc8bd14edc7a64bd c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cdc8bd14edc7a64bd c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c951754a85ecd0112) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5cba3cfdd4f02e8e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdc8bd14edc7a64bd c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd29ec2f6065df4d8 : PortOrder.Rule (edge c5cba3cfdd4f02e8e) :=
  PortOrder.labelled c5cba3cfdd4f02e8e (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c32726cface34934a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5cba3cfdd4f02e8e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c3384ef1ce9de602e c506505ea77394bb5) p)) (c32726cface34934a e.1) (c32726cface34934a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd7358d6a9ffa39e5 : PortOrder.Rule (edge ce3b8f07820a204ba) :=
  PortOrder.labelled ce3b8f07820a204ba (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce45d34dee9a8e1e3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce45d34dee9a8e1e3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca39e378dc655eacf) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce3b8f07820a204ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce45d34dee9a8e1e3 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cac9dd061511aa7cf : PortOrder.Rule (edge ce3b8f07820a204ba) :=
  PortOrder.labelled ce3b8f07820a204ba (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce3b8f07820a204ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3beede57e4309f99 : PortOrder.Rule (edge ca5df482a6ebb1474) :=
  PortOrder.labelled ca5df482a6ebb1474 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca3d5d39dc2062bec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca3d5d39dc2062bec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0c1ec5917be0b45b) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca5df482a6ebb1474.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca3d5d39dc2062bec c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4f4b7e3a639ec736 : PortOrder.Rule (edge ca5df482a6ebb1474) :=
  PortOrder.labelled ca5df482a6ebb1474 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    ca44f9bdfcec4f609 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca5df482a6ebb1474.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) p)) (ca44f9bdfcec4f609 e.1) (ca44f9bdfcec4f609 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c292bf59708b2c3d9 : PortOrder.Rule (edge cebb7c82718b04afa) :=
  PortOrder.labelled cebb7c82718b04afa (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfdc218791fefa0e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cfdc218791fefa0e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf8eba7d4df350c97) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cebb7c82718b04afa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfdc218791fefa0e7 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3390c80730545acb : PortOrder.Rule (edge cebb7c82718b04afa) :=
  PortOrder.labelled cebb7c82718b04afa (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c74518037297dbe4a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cebb7c82718b04afa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) p)) (c74518037297dbe4a e.1) (c74518037297dbe4a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2017f2860d7a3390 : PortOrder.Rule (edge ce045631c4abebce6) :=
  PortOrder.labelled ce045631c4abebce6 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c19311084e9b11255 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce045631c4abebce6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c3384ef1ce9de602e c506505ea77394bb5) p)) (c19311084e9b11255 e.1) (c19311084e9b11255 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbf4289816161f242 : PortOrder.Rule (edge c2231c2118939a7f1) :=
  PortOrder.labelled c2231c2118939a7f1 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2231c2118939a7f1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c516ea883e8a6f8ea : PortOrder.Rule (edge c618793e9c21acc54) :=
  PortOrder.labelled c618793e9c21acc54 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cc7717df21c53c032) (by exact @c7227043c9b76d235))
    cd32dc2d6952a758a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c618793e9c21acc54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c3384ef1ce9de602e c506505ea77394bb5) p)) (cd32dc2d6952a758a e.1) (cd32dc2d6952a758a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c870e57bec78b4ed7 : Universal (edge c95dec85cceca65fd) 12 :=
  combine_pieces c95dec85cceca65fd cd6549060a0192647 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 4 (by exact @ca31f54ecd36a256c) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c86f676fdb121d2b3 : Rule (edge c711bdb2353d34815) :=
  labelled_rule c711bdb2353d34815 c6bea9586df354b61 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1c62bde8ac45139b : Rule (edge c7b18f609782454d0) :=
  labelled_rule c7b18f609782454d0 c74e7cc0adea4e92c c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cbfc4a2e3182dccb2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6bf2f9561ecc8a04 : Rule (edge cd785e7a6c7fd4ab7) :=
  labelled_rule cd785e7a6c7fd4ab7 cc8d9684e4694c8e6 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c0fec4c9f09c8a4a1) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cba854332bca491fd : PortOrder.Rule (edge ce1073fb52ab942e4) :=
  PortOrder.labelled ce1073fb52ab942e4 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce1073fb52ab942e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3e9728a739b0f6d1 : PortOrder.Rule (edge c1faf1c2c1fcc0db7) :=
  PortOrder.labelled c1faf1c2c1fcc0db7 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c6bea9586df354b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1faf1c2c1fcc0db7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c6bea9586df354b61 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4acdb76670dd3f81 : PortOrder.Rule (edge cd23553e14ae672cb) :=
  PortOrder.labelled cd23553e14ae672cb (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c6bea9586df354b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd23553e14ae672cb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c6bea9586df354b61 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cea6faf6d9e3fd06b : PortOrder.Rule (edge cd1bba3ad515204f7) :=
  PortOrder.labelled cd1bba3ad515204f7 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c6bea9586df354b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd1bba3ad515204f7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c6bea9586df354b61 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbd0a25858d2743a8 : PortOrder.Rule (edge c6d1d6cdf6675a6c8) :=
  PortOrder.labelled c6d1d6cdf6675a6c8 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c6bea9586df354b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6d1d6cdf6675a6c8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c6bea9586df354b61 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cee007342637b11bc : Universal (edge cd9a2523627eabad8) 16 :=
  combine_pieces cd9a2523627eabad8 ca7041f2c8a3cbc40 c83106206266703c2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @c7ef576e8d13563da) (by exact @c46b9da885b877965) (by decide) (by decide)

def c019c763b93e48a36 : Rule (edge c6ae7a28c4eb8f36d) :=
  labelled_rule c6ae7a28c4eb8f36d c83106206266703c2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c46b9da885b877965) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccd7823d2cd585b5b : Rule (edge c6ae7a28c4eb8f36d) :=
  labelled_rule c6ae7a28c4eb8f36d c333a878e83ea8d96 cd6549060a0192647 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @ca31f54ecd36a256c) (by decide) (by decide)

theorem cf3249927a34b4fac : Universal (edge c4b264a56d3c92b90) 17 :=
  combine_pieces c4b264a56d3c92b90 c7f26bb9220e70106 c6bea9586df354b61 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c9d03c915279aafac) (by decide) (by decide)

def ca3239d2cbe4492bc : Rule (edge ca22c1777c45fd563) :=
  labelled_rule ca22c1777c45fd563 cadd78277c315770a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c0f4c800f4b48aa6d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbcd2c5dcdd3b015e : Rule (edge ca22c1777c45fd563) :=
  labelled_rule ca22c1777c45fd563 c4038fb9b25c265fd cd6549060a0192647 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @ca31f54ecd36a256c) (by decide) (by decide)

theorem c6eb8fc974df0da7c : Universal (edge c614f91938b18e7b8) 18 :=
  combine_pieces c614f91938b18e7b8 c7517c4eb6b9365ab c6bea9586df354b61 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c9d03c915279aafac) (by decide) (by decide)

def c62c09626df09b214 : Rule (edge cfd6ba7c0b1f956ee) :=
  labelled_rule cfd6ba7c0b1f956ee c23c160a343dda29e cd6549060a0192647 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @ca31f54ecd36a256c) (by decide) (by decide)

theorem c8ae5dc1164a43b04 : Universal (edge cb46239f4b72304b2) 19 :=
  combine_pieces cb46239f4b72304b2 c69d8d0d152c89ee5 c6bea9586df354b61 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @cc9f72d394a53c4be) (by exact @c9d03c915279aafac) (by decide) (by decide)

def c600b29ff32e5c870 : Rule (edge c6accc095fa8c4730) :=
  labelled_rule c6accc095fa8c4730 c610b7f39ce6e06a1 cd6549060a0192647 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @ca31f54ecd36a256c) (by decide) (by decide)

theorem c2e10b50c323b0a25 : Universal (edge c0e0fc3d3b7d15973) 19 :=
  combine_pieces c0e0fc3d3b7d15973 c83ff3929a3dc0067 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @c6b6d77a3a7fa65e5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7dd0496ee02a39cb : Rule (edge c6accc095fa8c4730) :=
  labelled_rule c6accc095fa8c4730 c333a878e83ea8d96 ce25cbce3c0f1f0b8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c09ee4d533082214e) (by decide) (by decide)

theorem cea97f5a39edba53c : Universal (edge ce4065bc6f629fa01) 20 :=
  combine_pieces ce4065bc6f629fa01 c014a5221047c15a2 c6bea9586df354b61 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @cc8b27ec988f3f5f0) (by exact @c9d03c915279aafac) (by decide) (by decide)

def c0bc4d30b46d692cd : Rule (edge cbafae4f2c228a9ec) :=
  labelled_rule cbafae4f2c228a9ec c8fc51f7eb37c7936 cd6549060a0192647 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @ca31f54ecd36a256c) (by decide) (by decide)

theorem c1b896601ace80f67 : Universal (edge c12bc9d2d51907628) 21 :=
  by_window ([cb79f36f1a70c619f, cf5b91ea16ac54255] : List (Rule (edge c12bc9d2d51907628))).get 21 7 0 (by decide) (by decide)

theorem c657405c605488888 : Universal (edge cbd17f4744f72641a) 20 :=
  by_window ([cd4c2806aad4ffb2c, cb82b55404868980e] : List (Rule (edge cbd17f4744f72641a))).get 20 7 0 (by decide) (by decide)

noncomputable def c864b2108ce28abbf : PortOrder.Rule (edge c82f1ca41eb263cd6) :=
  PortOrder.labelled c82f1ca41eb263cd6 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c78491d759f146f2c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c78491d759f146f2c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cb9595ec9cdce13ad) (by exact @c7227043c9b76d235))
    c218792440a951bf1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c82f1ca41eb263cd6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c78491d759f146f2c c506505ea77394bb5) p)) (c218792440a951bf1 e.1) (c218792440a951bf1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6174ceb455b19291 : PortOrder.Rule (edge c82f1ca41eb263cd6) :=
  PortOrder.labelled c82f1ca41eb263cd6 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    c9096e6d45256d10a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c82f1ca41eb263cd6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) p)) (c9096e6d45256d10a e.1) (c9096e6d45256d10a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccd7fdd4ea10d3605 : PortOrder.Rule (edge c82f1ca41eb263cd6) :=
  PortOrder.labelled c82f1ca41eb263cd6 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    c9096e6d45256d10a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c82f1ca41eb263cd6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) p)) (c9096e6d45256d10a e.1) (c9096e6d45256d10a e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6cca3a86380b1188 : PortOrder.Rule (edge c2e0c0cad2f53fac1) :=
  PortOrder.labelled c2e0c0cad2f53fac1 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c595ecadb6481bcd7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c595ecadb6481bcd7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca8580c49788c3709) (by exact @c7227043c9b76d235))
    c878616b35de29a92 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e0c0cad2f53fac1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c595ecadb6481bcd7 c506505ea77394bb5) p)) (c878616b35de29a92 e.1) (c878616b35de29a92 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0326f2bb5f7a005d : PortOrder.Rule (edge c2e0c0cad2f53fac1) :=
  PortOrder.labelled c2e0c0cad2f53fac1 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cd4c358dd9e1e8e93 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e0c0cad2f53fac1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) p)) (cd4c358dd9e1e8e93 e.1) (cd4c358dd9e1e8e93 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca26d8f5bbe3af345 : PortOrder.Rule (edge c2e0c0cad2f53fac1) :=
  PortOrder.labelled c2e0c0cad2f53fac1 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cd4c358dd9e1e8e93 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e0c0cad2f53fac1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) p)) (cd4c358dd9e1e8e93 e.1) (cd4c358dd9e1e8e93 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbcde8d620639eec6 : PortOrder.Rule (edge c93cb29503d04687c) :=
  PortOrder.labelled c93cb29503d04687c (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca88a29abe0508fa5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ca88a29abe0508fa5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ce276c4fcff498aa7) (by exact @c7227043c9b76d235))
    c4c6e256f416bd236 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c93cb29503d04687c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca88a29abe0508fa5 c506505ea77394bb5) p)) (c4c6e256f416bd236 e.1) (c4c6e256f416bd236 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4a67f25e7b64ed88 : PortOrder.Rule (edge c93cb29503d04687c) :=
  PortOrder.labelled c93cb29503d04687c (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cea62fa86e43d5b9f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c93cb29503d04687c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) p)) (cea62fa86e43d5b9f e.1) (cea62fa86e43d5b9f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5fd612083296f5f4 : PortOrder.Rule (edge c93cb29503d04687c) :=
  PortOrder.labelled c93cb29503d04687c (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cea62fa86e43d5b9f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c93cb29503d04687c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c6bea9586df354b61 c506505ea77394bb5) p)) (cea62fa86e43d5b9f e.1) (cea62fa86e43d5b9f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c859614f669595557 : PortOrder.Rule (edge cef9d956adfcba375) :=
  PortOrder.labelled cef9d956adfcba375 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7c52d9766cfaffc3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c7c52d9766cfaffc3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c3b65dd09d5522425) (by exact @c7227043c9b76d235))
    c878616b35de29a92 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cef9d956adfcba375.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7c52d9766cfaffc3 c506505ea77394bb5) p)) (c878616b35de29a92 e.1) (c878616b35de29a92 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3c4b73394cad18e5 : PortOrder.Rule (edge cef9d956adfcba375) :=
  PortOrder.labelled cef9d956adfcba375 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cef9d956adfcba375.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2cb304675be62cd9 : PortOrder.Rule (edge cef9d956adfcba375) :=
  PortOrder.labelled cef9d956adfcba375 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c9d03c915279aafac) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cef9d956adfcba375.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c6bea9586df354b61 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c354240cdb9b3ef41 : Rule (edge cdd996fb7208bfbb2) :=
  labelled_rule cdd996fb7208bfbb2 c7949b5e5ae8c8f67 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cb2497e48ba21490b : PortOrder.Rule (edge caac52de2b3476866) :=
  PortOrder.labelled caac52de2b3476866 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caac52de2b3476866.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6b4d03746381ca0f : PortOrder.Rule (edge c49b0d42486fd1e32) :=
  PortOrder.labelled c49b0d42486fd1e32 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c49b0d42486fd1e32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd06f209c38523dd1 : PortOrder.Rule (edge c23e0c8220ce11a15) :=
  PortOrder.labelled c23e0c8220ce11a15 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c23e0c8220ce11a15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceba7149fd3122536 : PortOrder.Rule (edge ce17169b613f555c9) :=
  PortOrder.labelled ce17169b613f555c9 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce17169b613f555c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8762debc0ebc85b9 : PortOrder.Rule (edge c9c3579d2d0ec6534) :=
  PortOrder.labelled c9c3579d2d0ec6534 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9c3579d2d0ec6534.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1f38e89985cefac4 : Universal (edge cbf5be2c467c3d7c9) 17 :=
  LeafCertificates.relabel cbf5be2c467c3d7c9 cbe62825f1a88a9b2 ([10, 1, 2, 3, 4, 5, 6, 7, 8, 13, 0, 14, 9, 11, 12, 15]).get false (by decide) (by decide) (by exact @c945b587d7939dc0a) (by decide)

theorem c91b3d3b0014c55a1 : Universal (edge c82b7d832aea1906f) 18 :=
  LeafCertificates.relabel c82b7d832aea1906f cce23e06ab78e5a3c ([10, 1, 2, 3, 4, 5, 6, 7, 8, 13, 0, 14, 9, 11, 12, 15, 16]).get false (by decide) (by decide) (by exact @c9b488b6993484434) (by decide)

theorem c3fcaec0eb4bc9c46 : Universal (edge c739f0f16c750e604) 19 :=
  LeafCertificates.relabel c739f0f16c750e604 c2fdafbb5e313fc9a ([10, 1, 2, 3, 4, 5, 6, 7, 8, 13, 0, 14, 9, 11, 12, 15, 16, 17]).get false (by decide) (by decide) (by exact @cada3e6b53e8087f5) (by decide)

theorem cd68caf805ac964d0 : Universal (edge c981b26b197caf4e9) 20 :=
  combine_pieces c981b26b197caf4e9 c014a5221047c15a2 c7949b5e5ae8c8f67 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @cc8b27ec988f3f5f0) (by exact @ccc08e3615f07357b) (by decide) (by decide)

theorem ccd1fc0ed649c820d : Universal (edge c7f00e845b8c86435) 19 :=
  by_window ([cf1d38d1b6346dfff, c8902c6c5eb00490e] : List (Rule (edge c7f00e845b8c86435))).get 19 7 0 (by decide) (by decide)

theorem c5a9be8fdd2674771 : Universal (edge cf2b1a7609b0f7e08) 23 :=
  by_window ([c019f5e5cbfe7bc7f, c379da94d230daecb] : List (Rule (edge cf2b1a7609b0f7e08))).get 23 7 0 (by decide) (by decide)

noncomputable def c53096703eeec51b3 : PortOrder.Rule (edge cea2b02eef00d9f44) :=
  PortOrder.labelled cea2b02eef00d9f44 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c73ffd74a8d219558 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c73ffd74a8d219558 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cfd2d59468f74d01f) (by exact @c7227043c9b76d235))
    c218792440a951bf1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cea2b02eef00d9f44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c73ffd74a8d219558 c506505ea77394bb5) p)) (c218792440a951bf1 e.1) (c218792440a951bf1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb1ce2fa0c3fa3c0 : PortOrder.Rule (edge cea2b02eef00d9f44) :=
  PortOrder.labelled cea2b02eef00d9f44 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    c9096e6d45256d10a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cea2b02eef00d9f44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (c9096e6d45256d10a e.1) (c9096e6d45256d10a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6321d4c383fabdf0 : PortOrder.Rule (edge cea2b02eef00d9f44) :=
  PortOrder.labelled cea2b02eef00d9f44 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    c9096e6d45256d10a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cea2b02eef00d9f44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (c9096e6d45256d10a e.1) (c9096e6d45256d10a e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c66013ab68d438a20 : PortOrder.Rule (edge cad17512ba6b41278) :=
  PortOrder.labelled cad17512ba6b41278 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c18cccbb1c7c974d5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c18cccbb1c7c974d5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c285a67b90b07d7c6) (by exact @c7227043c9b76d235))
    c878616b35de29a92 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad17512ba6b41278.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c18cccbb1c7c974d5 c506505ea77394bb5) p)) (c878616b35de29a92 e.1) (c878616b35de29a92 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9a22b3ead4c59e95 : PortOrder.Rule (edge cad17512ba6b41278) :=
  PortOrder.labelled cad17512ba6b41278 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cd4c358dd9e1e8e93 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad17512ba6b41278.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cd4c358dd9e1e8e93 e.1) (cd4c358dd9e1e8e93 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1c70a4c7cd339410 : PortOrder.Rule (edge cad17512ba6b41278) :=
  PortOrder.labelled cad17512ba6b41278 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cd4c358dd9e1e8e93 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad17512ba6b41278.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cd4c358dd9e1e8e93 e.1) (cd4c358dd9e1e8e93 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1aa759e811737d7c : PortOrder.Rule (edge cf162d708f64f1f68) :=
  PortOrder.labelled cf162d708f64f1f68 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca3157e3e9e27ac83 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ca3157e3e9e27ac83 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c0f55572ee7c14c4a) (by exact @c7227043c9b76d235))
    c4c6e256f416bd236 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf162d708f64f1f68.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca3157e3e9e27ac83 c506505ea77394bb5) p)) (c4c6e256f416bd236 e.1) (c4c6e256f416bd236 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4b639236b0a3c285 : PortOrder.Rule (edge cf162d708f64f1f68) :=
  PortOrder.labelled cf162d708f64f1f68 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cea62fa86e43d5b9f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf162d708f64f1f68.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cea62fa86e43d5b9f e.1) (cea62fa86e43d5b9f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c23770f0fb6133407 : PortOrder.Rule (edge cf162d708f64f1f68) :=
  PortOrder.labelled cf162d708f64f1f68 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cea62fa86e43d5b9f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf162d708f64f1f68.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cea62fa86e43d5b9f e.1) (cea62fa86e43d5b9f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3440de42d0dd04a1 : PortOrder.Rule (edge c4af74ea12235dcb3) :=
  PortOrder.labelled c4af74ea12235dcb3 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4af74ea12235dcb3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c27dfeee42ea5b0e8 : PortOrder.Rule (edge c4af74ea12235dcb3) :=
  PortOrder.labelled c4af74ea12235dcb3 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @ccc08e3615f07357b) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4af74ea12235dcb3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c7949b5e5ae8c8f67 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc9e6ffb6557bf0db : Rule (edge c441eaad3585d70d8) :=
  labelled_rule c441eaad3585d70d8 c2281ddfbab88c889 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @ce610258e1f1d19a3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c065190690441fdf4 : Rule (edge c6b8782e37076f63b) :=
  labelled_rule c6b8782e37076f63b c5d70246f2051cc44 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @ca10fb327315e9f66) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c7e2f41f3857f957c : PortOrder.Rule (edge cb7993632ca8440e0) :=
  PortOrder.labelled cb7993632ca8440e0 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb7993632ca8440e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c707d7caa05c73b6d : PortOrder.Rule (edge cc902be42e07fdc9b) :=
  PortOrder.labelled cc902be42e07fdc9b (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc902be42e07fdc9b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c32892c2d1373de66 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce31c832663e6776f : PortOrder.Rule (edge ce788419efb47da18) :=
  PortOrder.labelled ce788419efb47da18 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce788419efb47da18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c32892c2d1373de66 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb08bb593b2835f86 : PortOrder.Rule (edge cff21ea2ba614f854) :=
  PortOrder.labelled cff21ea2ba614f854 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cff21ea2ba614f854.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c32892c2d1373de66 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c42ed33b78918a1fe : PortOrder.Rule (edge c386326124c7ed127) :=
  PortOrder.labelled c386326124c7ed127 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c386326124c7ed127.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c32892c2d1373de66 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5637752e1f871bef : PortOrder.Rule (edge c3ee7797782dc5401) :=
  PortOrder.labelled c3ee7797782dc5401 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3ee7797782dc5401.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c32892c2d1373de66 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6b943d5700407b0e : PortOrder.Rule (edge c420fe49d5aea08e7) :=
  PortOrder.labelled c420fe49d5aea08e7 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c420fe49d5aea08e7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c32892c2d1373de66 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c67981846e24a5946 : PortOrder.Rule (edge c15dfa9667d437e16) :=
  PortOrder.labelled c15dfa9667d437e16 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c32892c2d1373de66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c15dfa9667d437e16.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c32892c2d1373de66 c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c572317eb80daf05c : PortOrder.Rule (edge c7dc30c9306f098aa) :=
  PortOrder.labelled c7dc30c9306f098aa (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7dc30c9306f098aa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c09b8f4b189ded1d6 c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cafffb8bd7ae9e490 : PortOrder.Rule (edge c7dc30c9306f098aa) :=
  PortOrder.labelled c7dc30c9306f098aa (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7dc30c9306f098aa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb4626ac5c602aec5 : PortOrder.Rule (edge c42403cbbdb66b040) :=
  PortOrder.labelled c42403cbbdb66b040 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c68775a8bd619ba6b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c68775a8bd619ba6b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf845473abad93bc0) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c42403cbbdb66b040.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c68775a8bd619ba6b c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c646bd8d2de7fb0d8 : PortOrder.Rule (edge c42403cbbdb66b040) :=
  PortOrder.labelled c42403cbbdb66b040 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c359873a4c135748c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c42403cbbdb66b040.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (c359873a4c135748c e.1) (c359873a4c135748c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca4d5b66494d928ab : PortOrder.Rule (edge c9dc690e6dcec60b9) :=
  PortOrder.labelled c9dc690e6dcec60b9 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9560b2a16d4ddeab c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9560b2a16d4ddeab c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c37b8e105cb53a79b) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9dc690e6dcec60b9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9560b2a16d4ddeab c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c61ac5fabb216499a : PortOrder.Rule (edge c9dc690e6dcec60b9) :=
  PortOrder.labelled c9dc690e6dcec60b9 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c37acdaefb315426a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9dc690e6dcec60b9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (c37acdaefb315426a e.1) (c37acdaefb315426a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c341e0f0f8a630a95 : PortOrder.Rule (edge c706cc5bafb1a3360) :=
  PortOrder.labelled c706cc5bafb1a3360 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4030b14291463b1b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4030b14291463b1b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd5b79bc82ab8c06b) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c706cc5bafb1a3360.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4030b14291463b1b c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1990cb97c2b0379b : PortOrder.Rule (edge c706cc5bafb1a3360) :=
  PortOrder.labelled c706cc5bafb1a3360 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c27fdfe6dc3d74611 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c706cc5bafb1a3360.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (c27fdfe6dc3d74611 e.1) (c27fdfe6dc3d74611 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7787102187390c78 : PortOrder.Rule (edge c4b2a4501590d7ce6) :=
  PortOrder.labelled c4b2a4501590d7ce6 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca638fdfc5e9d95db c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca638fdfc5e9d95db c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c01216405f3046d8c) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b2a4501590d7ce6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca638fdfc5e9d95db c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c23ef5839bbc39535 : PortOrder.Rule (edge c4b2a4501590d7ce6) :=
  PortOrder.labelled c4b2a4501590d7ce6 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c1595ab535598e004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b2a4501590d7ce6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (c1595ab535598e004 e.1) (c1595ab535598e004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb16b31df9ea07e0c : Universal (edge c787268cb4bae273b) 17 :=
  LeafCertificates.relabel c787268cb4bae273b c7f13429e1eb0beed ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c0659eced263881d7) (by decide)

noncomputable def c64fa0118b2399669 : PortOrder.Rule (edge c79a9fe3fe2e07844) :=
  PortOrder.labelled c79a9fe3fe2e07844 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c32726cface34934a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79a9fe3fe2e07844.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (c32726cface34934a e.1) (c32726cface34934a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c722dd375a2cae607 : PortOrder.Rule (edge c4f57d2f458923b0d) :=
  PortOrder.labelled c4f57d2f458923b0d (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    ca7fe2944198eecb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f57d2f458923b0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c32892c2d1373de66 c506505ea77394bb5) p)) (ca7fe2944198eecb9 e.1) (ca7fe2944198eecb9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1f3bf1b047fa464b : PortOrder.Rule (edge c815b7f403bef8842) :=
  PortOrder.labelled c815b7f403bef8842 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4af96c37bef60851 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4af96c37bef60851 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce47918fb0ac9d6c3) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c815b7f403bef8842.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4af96c37bef60851 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbc3a1dc20db39d4f : PortOrder.Rule (edge c815b7f403bef8842) :=
  PortOrder.labelled c815b7f403bef8842 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c815b7f403bef8842.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c17270776369baccf : PortOrder.Rule (edge c51d051933ff13d54) :=
  PortOrder.labelled c51d051933ff13d54 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c35694973a8111ebc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c35694973a8111ebc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce0930556ad8ed362) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c51d051933ff13d54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c35694973a8111ebc c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf08e9e96668b8a5a : PortOrder.Rule (edge c51d051933ff13d54) :=
  PortOrder.labelled c51d051933ff13d54 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    ca44f9bdfcec4f609 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c51d051933ff13d54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) p)) (ca44f9bdfcec4f609 e.1) (ca44f9bdfcec4f609 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0400e1ae8f61727f : PortOrder.Rule (edge cfc0f4588d00df420) :=
  PortOrder.labelled cfc0f4588d00df420 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7cbd17c599d928be c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7cbd17c599d928be c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7477c9cd6d985c12) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfc0f4588d00df420.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7cbd17c599d928be c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c554f5ec3a50770ed : PortOrder.Rule (edge cfc0f4588d00df420) :=
  PortOrder.labelled cfc0f4588d00df420 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c74518037297dbe4a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfc0f4588d00df420.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) p)) (c74518037297dbe4a e.1) (c74518037297dbe4a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c060b1ad7ef9f9046 : PortOrder.Rule (edge c483cd921821273f5) :=
  PortOrder.labelled c483cd921821273f5 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca89203c30a6529d9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca89203c30a6529d9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6f7d365ab9287edd) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c483cd921821273f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca89203c30a6529d9 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cedeffa9f2754cca7 : PortOrder.Rule (edge c483cd921821273f5) :=
  PortOrder.labelled c483cd921821273f5 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c19311084e9b11255 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c483cd921821273f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) p)) (c19311084e9b11255 e.1) (c19311084e9b11255 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13040bc755b79fe3 : PortOrder.Rule (edge c8ea6ba05c19b227a) :=
  PortOrder.labelled c8ea6ba05c19b227a (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c0a279989f17ffae6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8ea6ba05c19b227a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c32892c2d1373de66 c506505ea77394bb5) p)) (c0a279989f17ffae6 e.1) (c0a279989f17ffae6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c47be8d274c6eb145 : PortOrder.Rule (edge c558f41897f3ddf18) :=
  PortOrder.labelled c558f41897f3ddf18 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c356aa62900772bb5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c356aa62900772bb5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0e4127c534df87fc) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c558f41897f3ddf18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c356aa62900772bb5 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cec18ba77a1cd2bac : PortOrder.Rule (edge c558f41897f3ddf18) :=
  PortOrder.labelled c558f41897f3ddf18 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c558f41897f3ddf18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdac1425686052ab9 : PortOrder.Rule (edge cede3711c06357c31) :=
  PortOrder.labelled cede3711c06357c31 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c53d14b4d2fa07253 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c53d14b4d2fa07253 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c4386bb2f5febee95) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cede3711c06357c31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c53d14b4d2fa07253 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5325bf21b495efd9 : PortOrder.Rule (edge cede3711c06357c31) :=
  PortOrder.labelled cede3711c06357c31 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    cd32dc2d6952a758a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cede3711c06357c31.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) p)) (cd32dc2d6952a758a e.1) (cd32dc2d6952a758a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5f1ac4fd2ea4e708 : PortOrder.Rule (edge ca82829115df94c6e) :=
  PortOrder.labelled ca82829115df94c6e (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7346b84665d97a77 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7346b84665d97a77 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce2e96a17f1c6f6c0) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca82829115df94c6e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7346b84665d97a77 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3b3c06706a39d6bc : PortOrder.Rule (edge ca82829115df94c6e) :=
  PortOrder.labelled ca82829115df94c6e (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c19aacdc9d0f3e3f5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca82829115df94c6e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c32892c2d1373de66 c506505ea77394bb5) p)) (c19aacdc9d0f3e3f5 e.1) (c19aacdc9d0f3e3f5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c45655383c3f2f4b5 : PortOrder.Rule (edge cd3c14abfbcee35b0) :=
  PortOrder.labelled cd3c14abfbcee35b0 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1a8d35b7bbe5b5df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c1a8d35b7bbe5b5df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce86d7a1fa4e00503) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3c14abfbcee35b0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1a8d35b7bbe5b5df c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8aaa1adef32ad797 : PortOrder.Rule (edge cd3c14abfbcee35b0) :=
  PortOrder.labelled cd3c14abfbcee35b0 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c32892c2d1373de66 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c32892c2d1373de66 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @cdeac5c09e6948c58) (by exact @c7227043c9b76d235))
    c1a594600376af954 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3c14abfbcee35b0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c32892c2d1373de66 c506505ea77394bb5) p)) (c1a594600376af954 e.1) (c1a594600376af954 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cf09757e398bd842e : Universal (edge c7d028cb0c3a241ac) 11 :=
  combine_pieces c7d028cb0c3a241ac c88dd149036209be0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c2877cc28b07ebea3) (by exact @c23283b870e88006f) (by decide) (by decide)

def cf89192b5874ffb5f : Rule (edge c4338381d8aff4486) :=
  labelled_rule c4338381d8aff4486 cbd5483809732cccc c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c58e68a9df063009f : Rule (edge c38c43c5f2de18033) :=
  labelled_rule c38c43c5f2de18033 cc994fa5882001852 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c353e36e588307cca) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c53611a07b03b87d4 : Rule (edge c7af632f1f44daa90) :=
  labelled_rule c7af632f1f44daa90 c19d1145edf23de13 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cb97101fbe3d28022) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cfb9ff7c67e0e1114 : PortOrder.Rule (edge cb26de1c602c6f006) :=
  PortOrder.labelled cb26de1c602c6f006 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb26de1c602c6f006.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5e60bb5ea645ea1a : PortOrder.Rule (edge c6e9279ea05d0a381) :=
  PortOrder.labelled c6e9279ea05d0a381 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6e9279ea05d0a381.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbd5483809732cccc c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5dbe3667ecaa424b : PortOrder.Rule (edge c08216445827e8fb2) :=
  PortOrder.labelled c08216445827e8fb2 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c08216445827e8fb2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cbd5483809732cccc c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5c8826fb5a733efd : PortOrder.Rule (edge c4bec77dced841fa5) :=
  PortOrder.labelled c4bec77dced841fa5 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4bec77dced841fa5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cbd5483809732cccc c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca66b732ccdd48282 : PortOrder.Rule (edge c22933bd29e62d187) :=
  PortOrder.labelled c22933bd29e62d187 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c22933bd29e62d187.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cbd5483809732cccc c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c562b406fee3e43ad : PortOrder.Rule (edge c015c6155749b883c) :=
  PortOrder.labelled c015c6155749b883c (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c015c6155749b883c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cbd5483809732cccc c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c921fc4ee982012bf : PortOrder.Rule (edge c30ca1789e424bd57) :=
  PortOrder.labelled c30ca1789e424bd57 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cbd5483809732cccc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c30ca1789e424bd57.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cbd5483809732cccc c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c335a04a5bbc0ba16 : PortOrder.Rule (edge ca925825b7c928a1f) :=
  PortOrder.labelled ca925825b7c928a1f (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3babf8e4f1e88f1b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3babf8e4f1e88f1b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca0fa1dd4496b867f) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca925825b7c928a1f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3babf8e4f1e88f1b c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c871353f1c072a88a : PortOrder.Rule (edge ca925825b7c928a1f) :=
  PortOrder.labelled ca925825b7c928a1f (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca925825b7c928a1f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13726a9c4a089884 : PortOrder.Rule (edge cf55534ce1c70eaf4) :=
  PortOrder.labelled cf55534ce1c70eaf4 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c008ee44528e9566e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c008ee44528e9566e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2b9815858e85ec4e) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf55534ce1c70eaf4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c008ee44528e9566e c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfd8273c9fd62b750 : PortOrder.Rule (edge cf55534ce1c70eaf4) :=
  PortOrder.labelled cf55534ce1c70eaf4 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c359873a4c135748c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf55534ce1c70eaf4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) p)) (c359873a4c135748c e.1) (c359873a4c135748c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccf206536f18ab4ea : PortOrder.Rule (edge caafe8cb91029b9fc) :=
  PortOrder.labelled caafe8cb91029b9fc (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca40d20e4d06585cf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca40d20e4d06585cf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3af11e9c2de1d079) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caafe8cb91029b9fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca40d20e4d06585cf c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c44f4fa4a7399005e : PortOrder.Rule (edge caafe8cb91029b9fc) :=
  PortOrder.labelled caafe8cb91029b9fc (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c37acdaefb315426a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caafe8cb91029b9fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) p)) (c37acdaefb315426a e.1) (c37acdaefb315426a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd4f13ed27f03b3a1 : PortOrder.Rule (edge ca4b8152b5d3bc0e3) :=
  PortOrder.labelled ca4b8152b5d3bc0e3 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3cdc10a812b18cad c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3cdc10a812b18cad c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd4d13f731bcb5e5a) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca4b8152b5d3bc0e3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3cdc10a812b18cad c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca6aea33abdce0d1c : PortOrder.Rule (edge ca4b8152b5d3bc0e3) :=
  PortOrder.labelled ca4b8152b5d3bc0e3 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c27fdfe6dc3d74611 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca4b8152b5d3bc0e3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) p)) (c27fdfe6dc3d74611 e.1) (c27fdfe6dc3d74611 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c76357287a590e8af : PortOrder.Rule (edge cab4d200a524041d3) :=
  PortOrder.labelled cab4d200a524041d3 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4623e68d73cd9552 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4623e68d73cd9552 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce7453cd8245589f1) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cab4d200a524041d3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4623e68d73cd9552 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2cd36bc429d64dbf : PortOrder.Rule (edge cab4d200a524041d3) :=
  PortOrder.labelled cab4d200a524041d3 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c1595ab535598e004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cab4d200a524041d3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) p)) (c1595ab535598e004 e.1) (c1595ab535598e004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c041bc0c3d2bf4c33 : Universal (edge ca36baa4685a8fd63) 17 :=
  LeafCertificates.relabel ca36baa4685a8fd63 c179ec7498f40ba15 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c2a0b4ad7b78135ad) (by decide)

noncomputable def cf5bf1323a3113dd8 : PortOrder.Rule (edge c001cd02ceb9cba96) :=
  PortOrder.labelled c001cd02ceb9cba96 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c32726cface34934a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c001cd02ceb9cba96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 cbd5483809732cccc c506505ea77394bb5) p)) (c32726cface34934a e.1) (c32726cface34934a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8c6d7a7e6c0435e0 : PortOrder.Rule (edge cc148e2912db7c1c2) :=
  PortOrder.labelled cc148e2912db7c1c2 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c363d214acb4d709e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c363d214acb4d709e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd00b0f2cf73e1e49) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc148e2912db7c1c2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c363d214acb4d709e c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c148468bb0b261dff : PortOrder.Rule (edge cc148e2912db7c1c2) :=
  PortOrder.labelled cc148e2912db7c1c2 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc148e2912db7c1c2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4bbf95d4c4772114 : PortOrder.Rule (edge cbb11a530cbbbbd77) :=
  PortOrder.labelled cbb11a530cbbbbd77 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb0895899cf43ebe1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb0895899cf43ebe1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca04a1b4c7c8547c1) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbb11a530cbbbbd77.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb0895899cf43ebe1 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf453fc9ed886380b : PortOrder.Rule (edge cbb11a530cbbbbd77) :=
  PortOrder.labelled cbb11a530cbbbbd77 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    ca44f9bdfcec4f609 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbb11a530cbbbbd77.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) p)) (ca44f9bdfcec4f609 e.1) (ca44f9bdfcec4f609 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4928eb73d62c1c9c : PortOrder.Rule (edge c6a8303f0916577a7) :=
  PortOrder.labelled c6a8303f0916577a7 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c809fb9f576a003f8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c809fb9f576a003f8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd4048fdc4a422d83) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a8303f0916577a7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c809fb9f576a003f8 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9c652b5b803659a1 : PortOrder.Rule (edge c6a8303f0916577a7) :=
  PortOrder.labelled c6a8303f0916577a7 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c74518037297dbe4a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a8303f0916577a7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) p)) (c74518037297dbe4a e.1) (c74518037297dbe4a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c312e1d7ef65d44dc : PortOrder.Rule (edge c66d88a30cd8a09e4) :=
  PortOrder.labelled c66d88a30cd8a09e4 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce13abba3996c1513 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce13abba3996c1513 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5cbb3330df755f22) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c66d88a30cd8a09e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce13abba3996c1513 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1f5212e3d67d6145 : PortOrder.Rule (edge c66d88a30cd8a09e4) :=
  PortOrder.labelled c66d88a30cd8a09e4 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c19311084e9b11255 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c66d88a30cd8a09e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cbd5483809732cccc c506505ea77394bb5) p)) (c19311084e9b11255 e.1) (c19311084e9b11255 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce984ed86418168b3 : PortOrder.Rule (edge c545eacfbc26d9db8) :=
  PortOrder.labelled c545eacfbc26d9db8 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c08bd2bd4a3b5b070 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c08bd2bd4a3b5b070 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cedab4e143d7b3ddf) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c545eacfbc26d9db8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c08bd2bd4a3b5b070 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c310400f73f88cc45 : PortOrder.Rule (edge c545eacfbc26d9db8) :=
  PortOrder.labelled c545eacfbc26d9db8 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c545eacfbc26d9db8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb18d014c519c5a83 : PortOrder.Rule (edge cdcd4a2fbe790978a) :=
  PortOrder.labelled cdcd4a2fbe790978a (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce76ae6e6a147ef8b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce76ae6e6a147ef8b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cce76e930ccdece61) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdcd4a2fbe790978a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce76ae6e6a147ef8b c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c11d02cebd99d5d42 : PortOrder.Rule (edge cdcd4a2fbe790978a) :=
  PortOrder.labelled cdcd4a2fbe790978a (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cf25351b36c8ef763) (by exact @c7227043c9b76d235))
    cd32dc2d6952a758a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdcd4a2fbe790978a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cbd5483809732cccc c506505ea77394bb5) p)) (cd32dc2d6952a758a e.1) (cd32dc2d6952a758a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c5d6bb312eead0e3a : Rule (edge ce698bd8a80ca3a8e) :=
  labelled_rule ce698bd8a80ca3a8e c09b8f4b189ded1d6 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c44158d35525d1eca : Rule (edge c9f92b8c721cb06d1) :=
  labelled_rule c9f92b8c721cb06d1 c506505ea77394bb5 c52527bd3dad0d02f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c7d3737e095344dec) (by decide) (by decide)

def c8fc109c82c19cd78 : Rule (edge ce698bd8a80ca3a8e) :=
  labelled_rule ce698bd8a80ca3a8e c6908af8c87dfe9b6 cd6549060a0192647 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 12 (by exact @cad6b16d14ebaaee9) (by exact @ca31f54ecd36a256c) (by decide) (by decide)

def cc79dc51f5d12e556 : Rule (edge c5c3635450d88ff3c) :=
  labelled_rule c5c3635450d88ff3c c2afb0eb77bb789de c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c330cbdaab38270cd) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb9341c05de348152 : Rule (edge c095aba18f9e291d5) :=
  labelled_rule c095aba18f9e291d5 cfe566341ba80080e c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cf42d9a3acdd20aba) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c6394192952829695 : PortOrder.Rule (edge c242f6e52feaa4bca) :=
  PortOrder.labelled c242f6e52feaa4bca (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c242f6e52feaa4bca.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccffdff6a98fd6ebd : PortOrder.Rule (edge c7794c8ae595f9b28) :=
  PortOrder.labelled c7794c8ae595f9b28 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7794c8ae595f9b28.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c09b8f4b189ded1d6 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c77109dcc0405a174 : PortOrder.Rule (edge c98ded2348eb81883) :=
  PortOrder.labelled c98ded2348eb81883 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c98ded2348eb81883.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c09b8f4b189ded1d6 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c20166a22f73cd1a2 : PortOrder.Rule (edge c3ef39829798ba0f5) :=
  PortOrder.labelled c3ef39829798ba0f5 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3ef39829798ba0f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c09b8f4b189ded1d6 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf11dcd4fdb545400 : PortOrder.Rule (edge c64f07dac15a4611c) :=
  PortOrder.labelled c64f07dac15a4611c (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c64f07dac15a4611c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c09b8f4b189ded1d6 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cf260b803aae72223 : Universal (edge cb2226a29fd814fff) 16 :=
  combine_pieces cb2226a29fd814fff caa9b670edd814cb1 c83106206266703c2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @c834a1ebfbea65086) (by exact @c46b9da885b877965) (by decide) (by decide)

def c68c2a2278c8895ec : Rule (edge c8e090634c3e3b467) :=
  labelled_rule c8e090634c3e3b467 c506505ea77394bb5 c11eb112e3dbca5cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc89cd6daf1fdfcae) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

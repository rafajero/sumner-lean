import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def cd2164f901ac61071 : Rule (edge cb1cb73d5f9caf19a) :=
  labelled_rule cb1cb73d5f9caf19a cc2eba7a9b0b13c56 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cfeb8512931fb790d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4ae815913e644203 : Universal (edge c542af5057f3c763f) 13 :=
  combine_pieces c542af5057f3c763f ce9a9fe1773e586bb cfd21d5530251630c ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @c267b8ebe0c5e89f2) (by decide) (by decide)

noncomputable def c70dabf4097cdfe4a : PortOrder.Rule (edge c3efbd864916ee21e) :=
  PortOrder.labelled c3efbd864916ee21e (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 13 10 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ca03a1c405761580e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd ca03a1c405761580e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c020b8d053c5c4252) (by exact @c7227043c9b76d235))
    c7e6cfe32d1a8ac93 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3efbd864916ee21e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ca03a1c405761580e c506505ea77394bb5) p)) (c7e6cfe32d1a8ac93 e.1) (c7e6cfe32d1a8ac93 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf98edabd40b6cbee : PortOrder.Rule (edge c69dc09836ef9e152) :=
  PortOrder.labelled c69dc09836ef9e152 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cfceb8c5cf8046df2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cfceb8c5cf8046df2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cc1fd57bc9ebaa58a) (by exact @c7227043c9b76d235))
    ce5c8026508b1003d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c69dc09836ef9e152.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cfceb8c5cf8046df2 c506505ea77394bb5) p)) (ce5c8026508b1003d e.1) (ce5c8026508b1003d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4d3c179989e96ead : Universal (edge ca64d3b95d4ccd371) 14 :=
  by_window ([caa59f7f70065e3dd] : List (Rule (edge ca64d3b95d4ccd371))).get 14 0 7 (by decide) (by decide)

def c45720254613f126c : Rule (edge cce21ac009cc76aae) :=
  labelled_rule cce21ac009cc76aae c506505ea77394bb5 c4ab210408f043ec9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @caae491bf0865a9b3) (by decide) (by decide)

def c9df8906fc81dfbd7 : Rule (edge c7efec8037d4d31f8) :=
  labelled_rule c7efec8037d4d31f8 c506505ea77394bb5 cfb7868f2e03870eb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c8bb6d7237ed43eab) (by decide) (by decide)

def c387a5e462d8c6848 : Rule (edge cc74847346cb5a408) :=
  labelled_rule cc74847346cb5a408 c506505ea77394bb5 c717f48ff663ed244 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @caf472a424ca53f3b) (by decide) (by decide)

def cdacb126be2fb5102 : Rule (edge c56dc5df85b14aa31) :=
  labelled_rule c56dc5df85b14aa31 c506505ea77394bb5 ce6e29ace65e3c509 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c830cbc806a2234f1) (by decide) (by decide)

def c0cde49ab1d98a359 : Rule (edge c190c0b3668904028) :=
  labelled_rule c190c0b3668904028 c506505ea77394bb5 c5fdef6f94d0085d3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce4e36765a52c32ba) (by decide) (by decide)

def c4294cd43674f00fb : Rule (edge c9e17c93032be4104) :=
  labelled_rule c9e17c93032be4104 c506505ea77394bb5 cacb2343f0bb26b20 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cc2ea7751436e6129) (by decide) (by decide)

def c85107eacb2cf7e2c : Rule (edge cd94c677547bf88b8) :=
  labelled_rule cd94c677547bf88b8 c506505ea77394bb5 c604d4ced79316c8b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cd209cb030640adc9) (by decide) (by decide)

theorem ce785ef0f05a6bdac : Universal (edge c3e2bf66ed6b41059) 18 :=
  by_window ([c63e8b079a43c0c70] : List (Rule (edge c3e2bf66ed6b41059))).get 18 0 9 (by decide) (by decide)

def ced4e611f8a500afd : Rule (edge c6e3aef26e7d01523) :=
  labelled_rule c6e3aef26e7d01523 c8f63ba9ec8f3cb5a c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c452d70a31cc2e5ef) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb2a32eed62354fea : Rule (edge c6e3aef26e7d01523) :=
  labelled_rule c6e3aef26e7d01523 c506505ea77394bb5 c79bdd819b90a7c34 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cf8f67a1ccd881688) (by decide) (by decide)

theorem c5d47bae03d533f18 : Universal (edge c4d5763c17e694970) 12 :=
  by_window ([c8357fa6f6aa88d27, c0835ae0645d5bfa2] : List (Rule (edge c4d5763c17e694970))).get 12 4 2 (by decide) (by decide)

def c2476ff0ebdb1a1fe : Rule (edge cb56c97521c119048) :=
  labelled_rule cb56c97521c119048 c506505ea77394bb5 c27cf7953dd8b113a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c70523e28e8ffed26) (by decide) (by decide)

theorem ceab3c2c9dd31e21a : Universal (edge ca8b6a3cbbdf3cb93) 14 :=
  by_window ([ce5fa38e1c8bdcd41, c131fbdfcf954f1d4] : List (Rule (edge ca8b6a3cbbdf3cb93))).get 14 5 2 (by decide) (by decide)

def c72e3a0fa803f2ebd : Rule (edge c85f7018ad45943f6) :=
  labelled_rule c85f7018ad45943f6 c506505ea77394bb5 c657f805e710e1720 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cfd9a3760c8210dc2) (by decide) (by decide)

theorem c107925af39f77ddb : Universal (edge c7efa76190f4c6625) 16 :=
  by_window ([c0f1db1c259fef19e, c53efdbe97cf11858] : List (Rule (edge c7efa76190f4c6625))).get 16 6 2 (by decide) (by decide)

def c2af9a1a390ea440c : Rule (edge c91080fc8515bc4d8) :=
  labelled_rule c91080fc8515bc4d8 c506505ea77394bb5 c83990c90dcdd2d87 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c156dd59b1d243984) (by decide) (by decide)

theorem c40d5028de3192111 : Universal (edge ccd7727f233932711) 18 :=
  by_window ([cabe267fb857c740e, c1e775d7f921b1371] : List (Rule (edge ccd7727f233932711))).get 18 7 2 (by decide) (by decide)

theorem c826d99fbd1d1a0e7 : Universal (edge c5f2da4e15b509d7d) 16 :=
  by_window ([c4287a9c78bd41d58, c17aa5bcaa313ec9b] : List (Rule (edge c5f2da4e15b509d7d))).get 16 7 1 (by decide) (by decide)

def c028bbc3e3abc42ae : Rule (edge c99b0d7f110269003) :=
  labelled_rule c99b0d7f110269003 cc41115d31640a09c cf6e31052a120d75e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 2 (by exact @c531d89ddfd732936) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cc97f1f28857d9823 : Rule (edge c317ad1db70535181) :=
  labelled_rule c317ad1db70535181 cc41115d31640a09c c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 1 (by exact @c531d89ddfd732936) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cf44b20564804180d : Rule (edge cd6eab29d18b0e82a) :=
  labelled_rule cd6eab29d18b0e82a cc41115d31640a09c ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

theorem cd2ff7aa977527d65 : Universal (edge c6a2a73cc69847c07) 11 :=
  by_window ([c040528547e1d2ca8, cf685097703500793] : List (Rule (edge c6a2a73cc69847c07))).get 11 3 2 (by decide) (by decide)

def c7378029dba31a94b : Rule (edge cae54b5c3108f6363) :=
  labelled_rule cae54b5c3108f6363 c506505ea77394bb5 c5d91313342a1573d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c10a94ae25b58d444) (by decide) (by decide)

theorem cff8143666cda583a : Universal (edge cbdae09f5d23f3daf) 13 :=
  by_window ([c82a6b9fe74db068c, cc1033c9c324c9613] : List (Rule (edge cbdae09f5d23f3daf))).get 13 4 2 (by decide) (by decide)

def c6e03a246fd9fe884 : Rule (edge c83a0c51bf1afa694) :=
  labelled_rule c83a0c51bf1afa694 c506505ea77394bb5 cf675e4f847264ddc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c0494cbfcffc84b8d) (by decide) (by decide)

theorem c609b95e552e7cf4d : Universal (edge cb437ef57cee460c9) 15 :=
  by_window ([cb9d845f6e092cb4a, cc7c5ec556f2e6364] : List (Rule (edge cb437ef57cee460c9))).get 15 5 2 (by decide) (by decide)

def ca0bb289a1333000d : Rule (edge c3b86caad46a1a2ca) :=
  labelled_rule c3b86caad46a1a2ca c506505ea77394bb5 ce2332fab336e0a93 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c0e82928196ef3174) (by decide) (by decide)

theorem cfe7e20a02d803e6b : Universal (edge c82ad8bd9e11363d3) 17 :=
  by_window ([c24693ce6baf2f0eb, c41ac1319aebc7a8f] : List (Rule (edge c82ad8bd9e11363d3))).get 17 6 2 (by decide) (by decide)

theorem c137a8c0415131e25 : Universal (edge cfe84d1ea04da0720) 16 :=
  by_window ([c6c864e950eb91d16, c4950f68eb1211782] : List (Rule (edge cfe84d1ea04da0720))).get 16 6 1 (by decide) (by decide)

def c20b4618aa7db5c26 : Rule (edge cb003bf7cb1710f54) :=
  labelled_rule cb003bf7cb1710f54 c610b7f39ce6e06a1 c8568876c05581db9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @cd892128fe0479434) (by decide) (by decide)

theorem c36c912e33654c194 : Universal (edge c950e2680d78b690a) 15 :=
  by_window ([ce8ecc05c5c19b5e7] : List (Rule (edge c950e2680d78b690a))).get 15 7 1 (by decide) (by decide)

def cf7c3affb872fda46 : Rule (edge c96fdc459974ec947) :=
  labelled_rule c96fdc459974ec947 c8fc51f7eb37c7936 c8568876c05581db9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @cd892128fe0479434) (by decide) (by decide)

theorem c239fc06f7f34e465 : Universal (edge cfe0eaac91aeb3dd8) 14 :=
  by_window ([c674701ae4988502f, c168e006d0c08b92c] : List (Rule (edge cfe0eaac91aeb3dd8))).get 14 3 2 (by decide) (by decide)

def c50b5b23b86e3412a : Rule (edge c9fa57db209e5a1d9) :=
  labelled_rule c9fa57db209e5a1d9 c506505ea77394bb5 c32c1b89d678c3ec1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c407ee2405c7b2b62) (by decide) (by decide)

theorem cf0886c772354fb69 : Universal (edge ceda454f7bf93fa49) 16 :=
  by_window ([c2750ed9493521691, c2e58c956d2ef907e] : List (Rule (edge ceda454f7bf93fa49))).get 16 4 2 (by decide) (by decide)

def cc040dcffad292fa5 : Rule (edge c741624b7f30f64c0) :=
  labelled_rule c741624b7f30f64c0 c506505ea77394bb5 caee3a944155c0239 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cc21e16d226e516d8) (by decide) (by decide)

theorem c1a8d08634e829ba7 : Universal (edge c0ae37ef04ff5dc83) 18 :=
  by_window ([c7656019e9ed13b68, ca29abeb8ecc08e0d] : List (Rule (edge c0ae37ef04ff5dc83))).get 18 5 2 (by decide) (by decide)

theorem c410feed88e155822 : Universal (edge c3ee4f0a90ec480f6) 17 :=
  by_window ([cf99e486112af6ebc] : List (Rule (edge c3ee4f0a90ec480f6))).get 17 5 4 (by decide) (by decide)

def c5e297cb2ce4fc0b5 : Rule (edge c8105f191ed34f140) :=
  labelled_rule c8105f191ed34f140 c23c160a343dda29e c5673b25d288305bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c549983805b7b1223) (by decide) (by decide)

theorem cef712aba9b3e1779 : Universal (edge c458979d1229cca63) 17 :=
  by_window ([c2671594262b8607c] : List (Rule (edge c458979d1229cca63))).get 17 3 6 (by decide) (by decide)

theorem ca8b08a2e05be6a5a : Universal (edge c215c22f04a64d017) 15 :=
  by_window ([c9ac4c874f1485c73] : List (Rule (edge c215c22f04a64d017))).get 15 3 5 (by decide) (by decide)

theorem cea87eb3f2bc72606 : Universal (edge ceba6991774b89ad7) 12 :=
  by_window ([c1a5c8f62faea5c41, cb56ce8a2838c3e6e] : List (Rule (edge ceba6991774b89ad7))).get 12 6 0 (by decide) (by decide)

def cc685ea37555a2886 : Rule (edge c82c042589d150803) :=
  labelled_rule c82c042589d150803 c099c7de27e4fd718 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 3 (by exact @c496e1138f349daee) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c7fc82f3ac596236e : Universal (edge c31c37b2f9ddbeef9) 11 :=
  by_window ([cad7463ceaad49805, cbfdb7ac2c9fa3af6] : List (Rule (edge c31c37b2f9ddbeef9))).get 11 3 3 (by decide) (by decide)

theorem cf6541f4d1857485c : Universal (edge c450684e407155271) 11 :=
  combine_pieces c450684e407155271 c5fe69c5c66c72797 c6908af8c87dfe9b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2]).get
    11 4 (by exact @cd0e54f845025da0a) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem cbe6b6a5458f61eef : Universal (edge c6200cfaee516edbf) 12 :=
  by_window ([c6c99f14c330a5c80, c3fa53d6122c49fa6] : List (Rule (edge c6200cfaee516edbf))).get 12 0 6 (by decide) (by decide)

theorem c8a0f81756cc5a5d6 : Universal (edge c44b60ebbb807fc8a) 15 :=
  by_window ([c968cca677dcfb584, c2830cb15fac8fec9] : List (Rule (edge c44b60ebbb807fc8a))).get 15 0 6 (by decide) (by decide)

def c728232975f69635e : Rule (edge cf8c8cf4915297799) :=
  labelled_rule cf8c8cf4915297799 cef1ba6dc66b9d0e9 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    12 6 (by exact @cc8246749a8c928bd) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c55abdcad11d20427 : Rule (edge c7823784e1169c963) :=
  labelled_rule c7823784e1169c963 c506505ea77394bb5 c870252e8e7e71ec9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c374b1b9980b25eed) (by decide) (by decide)

def cd78d71967dcf497a : Rule (edge c06f65a8e8b2ca9c4) :=
  labelled_rule c06f65a8e8b2ca9c4 c7f2b736bcd9c0cec c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8]).get
    10 6 (by exact @c4ff69405fb10f771) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cdce7a2ff4ff3d89f : Universal (edge c973175dff893317f) 15 :=
  combine_pieces c973175dff893317f c5fe69c5c66c72797 ce9a9fe1773e586bb ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 8 (by exact @cd0e54f845025da0a) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

theorem c92458c72f04d6e4d : Universal (edge cec194e6d48db8629) 18 :=
  by_window ([cc37b923ca41c30f8, cb1c899828891a8d6] : List (Rule (edge cec194e6d48db8629))).get 18 0 6 (by decide) (by decide)

theorem cefa583c52ac30147 : Universal (edge c762cfb24d5c4a0f4) 12 :=
  by_window ([cfac681874f2e3b7f, cd31afaa131603619] : List (Rule (edge c762cfb24d5c4a0f4))).get 12 6 0 (by decide) (by decide)

theorem c338e18c2570b0335 : Universal (edge c63aa8836c8c14768) 14 :=
  by_window ([c6b7944546e987854, ce5ef0aede1485547] : List (Rule (edge c63aa8836c8c14768))).get 14 0 4 (by decide) (by decide)

theorem cf54af7bbdc42c1e8 : Universal (edge c5697bdab40b3a823) 11 :=
  by_window ([ce6d884e3766542cd, c09968543f0e09f9d] : List (Rule (edge c5697bdab40b3a823))).get 11 0 4 (by decide) (by decide)

theorem ca975629100fcaf30 : Universal (edge cf5182730637a8530) 17 :=
  combine_pieces cf5182730637a8530 c21d6b4b6e2e72874 c5fe69c5c66c72797 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @c96a43e456a0e89a4) (by exact @cd0e54f845025da0a) (by decide) (by decide)

def c1a30bf239f106e90 : Rule (edge c679f5c10ee3c46a4) :=
  labelled_rule c679f5c10ee3c46a4 c049bc4354009c4b3 c3e2c7fa60d5aaeb4 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 6 (by exact @c919bcce43d6649cf) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c731c98f979dd655c : Rule (edge cc83048980265dbeb) :=
  labelled_rule cc83048980265dbeb c506505ea77394bb5 c61c7717b42922b11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cf4f32aaf7a6b6364) (by decide) (by decide)

theorem c25dec165aabd898a : Universal (edge c259d838daf1c3e3b) 18 :=
  combine_pieces c259d838daf1c3e3b c66fe8c4eedcf99b7 c5fe69c5c66c72797 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @c05e2d8f6662d9e7a) (by exact @cd0e54f845025da0a) (by decide) (by decide)

theorem cdafbacf7034399ae : Universal (edge c543d5f2c46656922) 14 :=
  by_window ([c0b1998e978240ed5, c278e47292dc5c005, cd1881a7b985bf462] : List (Rule (edge c543d5f2c46656922))).get 14 3 3 (by decide) (by decide)

def cb92b95c56f53bb6b : Rule (edge cc4877d664b7dfc66) :=
  labelled_rule cc4877d664b7dfc66 c39922b1b82fd3bdd c4058fe9fa3f5eeef ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @cdfbcc4dc5bc7838d) (by decide) (by decide)

theorem cec99f5f729bbdda5 : Universal (edge cc30c5fc0fe49aeeb) 16 :=
  by_window ([ca657b1edab3deb0b, c5603eecbcc1c7207, cfbb8ac4457ea3132] : List (Rule (edge cc30c5fc0fe49aeeb))).get 16 3 4 (by decide) (by decide)

theorem c69b284b4f4a2ff04 : Universal (edge c52009381924594f7) 15 :=
  by_window ([c6edaafefc29a1ff2, c477451d2e216477d, cc3c5216df5f65188] : List (Rule (edge c52009381924594f7))).get 15 3 4 (by decide) (by decide)

theorem c90437bb6ea41af9d : Universal (edge c531d34c058351c05) 17 :=
  by_window ([cd4d45d78de9612fa, c747be3d0da3ed5b1, c4d05de3f105de1f5] : List (Rule (edge c531d34c058351c05))).get 17 3 5 (by decide) (by decide)

theorem cf2c890282efaa2ee : Universal (edge c21da3823cc625f22) 18 :=
  by_window ([c732dbfaee0c3ea53, ce7af325a111b97b9, cc78bbd69f852bdd9] : List (Rule (edge c21da3823cc625f22))).get 18 3 5 (by decide) (by decide)

def ca17749f2badb7875 : Rule (edge cadbfcb15cdaf4be4) :=
  labelled_rule cadbfcb15cdaf4be4 c39922b1b82fd3bdd c8a6d03f29525f262 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @c79257856e921e584) (by decide) (by decide)

def c9dc978a50f3f1dfd : Rule (edge c44e7b850c17ea16c) :=
  labelled_rule c44e7b850c17ea16c c39922b1b82fd3bdd c9f1cafa7408dfb38 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @c3fec1635b579e5ff) (by decide) (by decide)

theorem c2521e3377f8de539 : Universal (edge ce637033a59886786) 13 :=
  by_window ([c6482eabc74c94915, c3e331b6df62fe698, ccf187556f2455db0] : List (Rule (edge ce637033a59886786))).get 13 3 2 (by decide) (by decide)

theorem c4bec72991a7552fa : Universal (edge c2a0324987ab9f168) 15 :=
  by_window ([c500708fa2c0d9134, c3626f1976e8ea74d, c7b15a9760c23b1fa] : List (Rule (edge c2a0324987ab9f168))).get 15 3 3 (by decide) (by decide)

theorem cb4b2be2d17b40b9b : Universal (edge c44cac58cf62d20eb) 11 :=
  LeafCertificates.relabel c44cac58cf62d20eb c5fe69c5c66c72797 ([4, 1, 5, 6, 0, 2, 3]).get false (by decide) (by decide) (by exact @cd0e54f845025da0a) (by decide)

theorem c6af719a74e50b423 : Universal (edge c3dcce8a6c0da4642) 15 :=
  by_window ([cd240d7b5fede0409, c3bd610176ed2abf2] : List (Rule (edge c3dcce8a6c0da4642))).get 15 4 4 (by decide) (by decide)

theorem c62c84872cc50f8bd : Universal (edge c0ea8e52a5bfa5a82) 17 :=
  by_window ([c83e14a4889e75cd7, c55e76bf63bc777b4, cd38e5583cbba7b28] : List (Rule (edge c0ea8e52a5bfa5a82))).get 17 3 4 (by decide) (by decide)

def cf846df5aee5e60f8 : Rule (edge ccf360c4611c0d2b6) :=
  labelled_rule ccf360c4611c0d2b6 c39922b1b82fd3bdd cd6034776126980eb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @ce2870fa23deaf3f9) (by decide) (by decide)

theorem cbbbfa37dfabb946b : Universal (edge cca6a4475c7470d6a) 15 :=
  by_window ([c95f66ebd77111644, cd12bc2cc184e7e86] : List (Rule (edge cca6a4475c7470d6a))).get 15 4 4 (by decide) (by decide)

def cb13a5d335d6564c2 : Rule (edge c19fc96e0029a3c04) :=
  labelled_rule c19fc96e0029a3c04 ca62d18ca48b3dfa8 cd6034776126980eb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @c0438b30a0b68fe7b) (by exact @ce2870fa23deaf3f9) (by decide) (by decide)

def c47338d2c085624bb : Rule (edge ca31b558eacfa46cb) :=
  labelled_rule ca31b558eacfa46cb ca62d18ca48b3dfa8 c5fe7407cc4bd797a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    4 12 (by exact @c0438b30a0b68fe7b) (by exact @ca3335373f6aa1caf) (by decide) (by decide)

def ce0fd85f41d61a241 : Rule (edge cd2168987b331593a) :=
  labelled_rule cd2168987b331593a c333a878e83ea8d96 c02f0697c085855b0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cd5ec8708f7a2c3dc) (by decide) (by decide)

def c101b6a5ae5e18ca2 : Rule (edge cc2200d9ae196df88) :=
  labelled_rule cc2200d9ae196df88 c333a878e83ea8d96 ce5e10295d9167c12 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c5aa290bde868023a) (by decide) (by decide)

theorem ca3d4ea2d8f6e19b1 : Universal (edge c08d53ae582677b5c) 10 :=
  by_window ([c5d4cfe7e6aa97337, c095592de90358044] : List (Rule (edge c08d53ae582677b5c))).get 10 2 3 (by decide) (by decide)

theorem c5ef552ec9c53a07f : Universal (edge c3ddeadd64e057bac) 8 :=
  LeafCertificates.relabel c3ddeadd64e057bac c02f0697c085855b0 ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @cd5ec8708f7a2c3dc) (by decide)

def c4fa835a9bf609e50 : Rule (edge ce129fb70b128ad66) :=
  labelled_rule ce129fb70b128ad66 c6dbc86fb67d52fe3 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    12 2 (by exact @c7ea50345a46035e8) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce040b6f57beb760e : Rule (edge c2658c7c529017485) :=
  labelled_rule c2658c7c529017485 c6dbc86fb67d52fe3 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    12 3 (by exact @c7ea50345a46035e8) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s3pruned (j e : ℕ) (small : 12+j<19) (enough : s3coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2658c7c529017485) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c350199eada7b243b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c645749a89575280c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2794a974edbb8cfc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c43117e726183db05) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdcf8e66381db622b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c13339223597f6828) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1a755a09778b274 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9cb16d50f3d8007b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb9bcd5a176701399 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c79fda9cae26f8235) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c614228d4f4856820 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c56117a9161472c6e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0465587d2fa34738 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c643beb79cacce374) (by omega)

def cfccb31416ef2c67d : Rule (edge c7188d0d1ee60f961) :=
  labelled_rule c7188d0d1ee60f961 c39922b1b82fd3bdd c05b01a9054ac4175 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @ceaa10362d3b57e52) (by decide) (by decide)

theorem cb280ae1ad77904a5 : Universal (edge c1a047f5132597b66) 11 :=
  by_window ([cad1bbf822a614156, c1703b99ca64302ad] : List (Rule (edge c1a047f5132597b66))).get 11 5 0 (by decide) (by decide)

theorem c8e1b072379b01a93 : Universal (edge c9f7e7f9e735e3969) 10 :=
  by_window ([c35a8b42386364513, c6df36e44849644bf] : List (Rule (edge c9f7e7f9e735e3969))).get 10 4 0 (by decide) (by decide)

theorem cda602b2e191c54af : Universal (edge ca0179bf547283cf9) 12 :=
  LeafCertificates.relabel ca0179bf547283cf9 cef1ba6dc66b9d0e9 ([5, 2, 6, 1, 3, 4, 0, 7, 8, 9]).get false (by decide) (by decide) (by exact @cc8246749a8c928bd) (by decide)

theorem c1eb18eee52afc0f5 : Universal (edge ce7b2573be2e0d59a) 13 :=
  by_window ([ce49c4de581ceaae0, cf1181d887fdd9619] : List (Rule (edge ce7b2573be2e0d59a))).get 13 5 0 (by decide) (by decide)

theorem ce20f21baa9e982dd : Universal (edge c3c1a911e867db59a) 13 :=
  by_window ([caeec8dd3c0d46174, c9283ece4359acdd7] : List (Rule (edge c3c1a911e867db59a))).get 13 0 4 (by decide) (by decide)

def cafd5a34fc606b761 : Rule (edge cff13203c316e7799) :=
  labelled_rule cff13203c316e7799 c39922b1b82fd3bdd cd2cce6e319a5514b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c0871eafade17c954) (by decide) (by decide)

theorem ca788e3614ccd171a : Universal (edge caf03e93f63e45beb) 15 :=
  LeafCertificates.relabel caf03e93f63e45beb c049bc4354009c4b3 ([5, 2, 6, 1, 3, 4, 0, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @c919bcce43d6649cf) (by decide)

theorem c5a95a95e85911acc : Universal (edge cfa5a6737a71bb9de) 11 :=
  by_window ([c121ab7a903f20439, ce3db3e8eef03f131] : List (Rule (edge cfa5a6737a71bb9de))).get 11 1 5 (by decide) (by decide)

def c627753aa8e6713d0 : Rule (edge ca066344dd7afdbb9) :=
  labelled_rule ca066344dd7afdbb9 c39922b1b82fd3bdd c352462ba2b3bfab1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c325d77255f0007f6) (by decide) (by decide)

def c4a4f4a95135e2560 : Rule (edge cbd70fbecee764dce) :=
  labelled_rule cbd70fbecee764dce c39922b1b82fd3bdd cda52b6b0a9f47604 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 17 (by exact @c066a270a282d42d0) (by exact @cf7a89301fd3df969) (by decide) (by decide)

def c20f3198a52724714 : Rule (edge c60799db272d8f9ed) :=
  labelled_rule c60799db272d8f9ed c39922b1b82fd3bdd c5a09098829669310 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c45aaf8e38d5de5d1) (by decide) (by decide)

theorem c7c380551aa36418d : Universal (edge c13f07c0420da3107) 13 :=
  by_window ([cea113f6dd51e3ccc, c35acce48a5969d5d] : List (Rule (edge c13f07c0420da3107))).get 13 4 3 (by decide) (by decide)

theorem c6d8e5b1755ba2c06 : Universal (edge c63a9fdf2d8424a7a) 13 :=
  by_window ([c3995f9f62b094e4d, c51f90dbeea2dba3e] : List (Rule (edge c63a9fdf2d8424a7a))).get 13 4 3 (by decide) (by decide)

def cc61354b3d708a532 : Rule (edge c9da612cf2d1daec7) :=
  labelled_rule c9da612cf2d1daec7 c506505ea77394bb5 c5a09098829669310 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c45aaf8e38d5de5d1) (by decide) (by decide)

def cf75afdbdb94913be : Rule (edge c9da612cf2d1daec7) :=
  labelled_rule c9da612cf2d1daec7 ce7a7e48eda7928e0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @ce8a1fa9142722bd2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd4d9b3fb7c995039 : Rule (edge c9da612cf2d1daec7) :=
  labelled_rule c9da612cf2d1daec7 c4038fb9b25c265fd c331bfce39162b8c6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c3a7505fbb2139a53) (by decide) (by decide)

theorem c588a5a9ab41ec76a : Universal (edge c6490564fe40332d6) 12 :=
  LeafCertificates.relabel c6490564fe40332d6 c6dbc86fb67d52fe3 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @c7ea50345a46035e8) (by decide)

def c2b741418978d6933 : Rule (edge ca389349b30294eab) :=
  labelled_rule ca389349b30294eab cf6e31052a120d75e c5a09098829669310 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inr (.inl 11)]).get
    2 14 (by exact @c7a9b827b73cf5980) (by exact @c45aaf8e38d5de5d1) (by decide) (by decide)

theorem ca3d398487315fa51 : Universal (edge c5b68179a8ce75502) 11 :=
  by_window ([cbd81ddcd09bf75e3, c1719dc077f581663] : List (Rule (edge c5b68179a8ce75502))).get 11 2 3 (by decide) (by decide)

theorem c7332a0fc0745ba93 : Universal (edge c86336c2743ed9143) 14 :=
  by_window ([cd9584b3b82f1f0bd, c3caa0de9fce7962a] : List (Rule (edge c86336c2743ed9143))).get 14 4 0 (by decide) (by decide)

theorem cd25ca1333ffdbc86 : Universal (edge cdcf55e477d10267b) 12 :=
  by_window ([c24f4bdf19aa23b31, c3aa336d8702f7f82] : List (Rule (edge cdcf55e477d10267b))).get 12 2 3 (by decide) (by decide)

def c705befce8428c522 : Rule (edge c50f14999308e8f3d) :=
  labelled_rule c50f14999308e8f3d c4781a4657d72e7b6 c5a09098829669310 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c45aaf8e38d5de5d1) (by decide) (by decide)

def c9d855d15de5c9342 : Rule (edge c50f14999308e8f3d) :=
  labelled_rule c50f14999308e8f3d c9444479062723e1a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @ce9f0fe66bd5e9bf7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca99a20b027c0e4ae : Rule (edge c50f14999308e8f3d) :=
  labelled_rule c50f14999308e8f3d c4038fb9b25c265fd c0c0e4432d6ec9e0f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c807c58fefbd18141) (by decide) (by decide)

theorem c7895fb0bc624bf6e : Universal (edge c82cacb787819a799) 13 :=
  by_window ([cb6c9753ccb1b15e7, c8f9c1ec2e2bd2d1c] : List (Rule (edge c82cacb787819a799))).get 13 4 0 (by decide) (by decide)

def cae6edf05d8a90719 : Rule (edge c686d776aa7ce9651) :=
  labelled_rule c686d776aa7ce9651 c4781a4657d72e7b6 c61865d147e01438e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @ccda6fa3a7854fb3b) (by decide) (by decide)

def c625cb4f4739e0b3a : Rule (edge c686d776aa7ce9651) :=
  labelled_rule c686d776aa7ce9651 ce968c9a0004dfb75 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @ceccc1de58599adef) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c350deaafc2eeb4f0 : Rule (edge c686d776aa7ce9651) :=
  labelled_rule c686d776aa7ce9651 c7d28f9cc003a9754 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8]).get
    11 3 (by exact @cdf1dc419fcd95970) (by exact @c23283b870e88006f) (by decide) (by decide)

def c14fb50b2dfbb26c0 : Rule (edge c686d776aa7ce9651) :=
  labelled_rule c686d776aa7ce9651 c333a878e83ea8d96 c0c0e4432d6ec9e0f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c807c58fefbd18141) (by decide) (by decide)

def c6cb3e9d83ef5663f : Rule (edge c423a3229a65ed782) :=
  labelled_rule c423a3229a65ed782 ca6b2d83ff4ba55d9 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7]).get
    9 3 (by exact @c131e5cc3b2167742) (by exact @c23283b870e88006f) (by decide) (by decide)

def cd78fab0f68ea5343 : Rule (edge c423a3229a65ed782) :=
  labelled_rule c423a3229a65ed782 c318e866e782d32cc c0c0e4432d6ec9e0f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c807c58fefbd18141) (by decide) (by decide)

theorem c153902b736bfd066 : Universal (edge c9a72eb0151e2b7e9) 14 :=
  by_window ([c11beb2bd649e9145, cbadab3d98fcbb000] : List (Rule (edge c9a72eb0151e2b7e9))).get 14 7 0 (by decide) (by decide)

def c16749d45eb2c2360 : Rule (edge c4e43f379ba8e20bc) :=
  labelled_rule c4e43f379ba8e20bc c39922b1b82fd3bdd c03d68b79e60f73df ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 16 (by exact @c066a270a282d42d0) (by exact @c1218eb4501908b58) (by decide) (by decide)

theorem cc7e98e5abc9868ca : Universal (edge c66da4302f4ca6f89) 15 :=
  LeafCertificates.relabel c66da4302f4ca6f89 ce7a7e48eda7928e0 ([0, 7, 11, 8, 9, 10, 1, 3, 4, 5, 2, 6]).get true (by decide) (by decide) (by exact @ce8a1fa9142722bd2) (by decide)

def ce78949a31ab665c8 : Rule (edge c37278ff69f9b991e) :=
  labelled_rule c37278ff69f9b991e c39922b1b82fd3bdd ce09df2d25f923eea ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c74b831032797813a) (by decide) (by decide)

def cd14e05305cdde5c0 : Rule (edge c38483c55391eeabe) :=
  labelled_rule c38483c55391eeabe c4038fb9b25c265fd c3165e793cc359389 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c60b695e6a2a53ae8) (by decide) (by decide)

def cea57aba8e57768f9 : Rule (edge c38483c55391eeabe) :=
  labelled_rule c38483c55391eeabe c506505ea77394bb5 c26c2f5e644e1f587 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c5f490811c59181a9) (by decide) (by decide)

def c1b0044931eb55ec3 : Rule (edge c5d7999ce820b82ae) :=
  labelled_rule c5d7999ce820b82ae c4038fb9b25c265fd ca65fae623a737205 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @ce68911e1060ea9bc) (by decide) (by decide)

def c8e6b776ff5a90535 : Rule (edge c24e01f24fd6dc593) :=
  labelled_rule c24e01f24fd6dc593 c3e2c7fa60d5aaeb4 c26c2f5e644e1f587 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c5f490811c59181a9) (by decide) (by decide)

def cc912484d2f2c5adc : Rule (edge cd1f29d68afcdc436) :=
  labelled_rule cd1f29d68afcdc436 ce9a9fe1773e586bb c26c2f5e644e1f587 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c5f490811c59181a9) (by decide) (by decide)

theorem ccbb2f9e87b254db7 : Universal (edge c4b82669a23e3959d) 16 :=
  by_window ([c34ca01c9937b6d90, cb4cde5496bd60883, c1e5c17b8e6944e86] : List (Rule (edge c4b82669a23e3959d))).get 16 4 3 (by decide) (by decide)

def c11b8c1e8a2806154 : Rule (edge c62d073e62b193a3f) :=
  labelled_rule c62d073e62b193a3f c7f26bb9220e70106 c05b01a9054ac4175 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @ccc703347109a2ab0) (by exact @ceaa10362d3b57e52) (by decide) (by decide)

theorem c86b137d94a6f855c : Universal (edge c2de8799870cf0c0a) 14 :=
  by_window ([c0893161969058d2f, c288f46b1e0a947e5] : List (Rule (edge c2de8799870cf0c0a))).get 14 7 0 (by decide) (by decide)

def c674c4bfbaf0c3f16 : Rule (edge c136b05e4d1941a96) :=
  labelled_rule c136b05e4d1941a96 c7f26bb9220e70106 c26c2f5e644e1f587 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c5f490811c59181a9) (by decide) (by decide)

def ce147e9037a534155 : Rule (edge c5b6959940f20ea2a) :=
  labelled_rule c5b6959940f20ea2a c506505ea77394bb5 c504016e2976c850d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def c6d229bd692c89827 : Rule (edge cc631f313b6c96326) :=
  labelled_rule cc631f313b6c96326 c6908af8c87dfe9b6 c504016e2976c850d ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def c0795a085ffb30570 : Rule (edge c4ddeab5ec406664f) :=
  labelled_rule c4ddeab5ec406664f c3e2c7fa60d5aaeb4 c504016e2976c850d ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def cf8d5a4132b4021ab : Rule (edge cbb45815e1642a103) :=
  labelled_rule cbb45815e1642a103 ce9a9fe1773e586bb c504016e2976c850d ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def c35bf0666984f9669 : Rule (edge c19ac34c87b1bcf5d) :=
  labelled_rule c19ac34c87b1bcf5d c21d6b4b6e2e72874 c504016e2976c850d ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def c93ae664bbe7c882b : Rule (edge cfc24130867a3bf99) :=
  labelled_rule cfc24130867a3bf99 c39922b1b82fd3bdd c504016e2976c850d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def c5f779d879fedf355 : Rule (edge cc3f6d0ec64316576) :=
  labelled_rule cc3f6d0ec64316576 ca62d18ca48b3dfa8 c504016e2976c850d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @c0438b30a0b68fe7b) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

theorem c4a9abb9c7614ad76 : Universal (edge ca8c551f3062e9dd4) 10 :=
  by_window ([c0952b9843c905094, c8cfc9c66ca19c300, c3594fc8140b1aa6b] : List (Rule (edge ca8c551f3062e9dd4))).get 10 0 5 (by decide) (by decide)

theorem c97ca75bbbb599771 : Universal (edge c084232bdb4eeb225) 12 :=
  LeafCertificates.relabel c084232bdb4eeb225 c4058fe9fa3f5eeef ([4, 1, 5, 0, 2, 3, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @cdfbcc4dc5bc7838d) (by decide)

theorem c25368d1ff3cf3661 : Universal (edge c06aabd9c3b7eeb56) 11 :=
  LeafCertificates.relabel c06aabd9c3b7eeb56 c05b01a9054ac4175 ([3, 1, 4, 0, 2, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @ceaa10362d3b57e52) (by decide)

def c39f181ba0c5d5105 : Rule (edge cf5ef1201280c0277) :=
  labelled_rule cf5ef1201280c0277 c99d576553ca542c1 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cd7b47183a05dad18) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8aff906260a0a016 : Rule (edge c79c468a6557d2cd2) :=
  labelled_rule c79c468a6557d2cd2 ce8133712dcb54768 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cb9fb399d13e2e484) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6f70c96d51671c06 : Universal (edge c5064304ac13eecb4) 14 :=
  ScoreSeed.by_scores ([ce1f1d094cd187094, c348f123fbbdae9cf, ce71088a598e06de4] : List (Rule (edge c5064304ac13eecb4))).get 14 6 7 (by decide) cfbb5a7775470d079

def c669448504c8c8b3d : Rule (edge cba16f3c860142b28) :=
  labelled_rule cba16f3c860142b28 c7f26bb9220e70106 c504016e2976c850d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def ccbb5df0d9ab27894 : Rule (edge c60bb6e84eaa0addb) :=
  labelled_rule c60bb6e84eaa0addb c7517c4eb6b9365ab c504016e2976c850d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

def c3dbf5adb6cae3b0f : Rule (edge c6cefcca97abb9c27) :=
  labelled_rule c6cefcca97abb9c27 c8879d1429aeecc3c c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c43f00005afb2b3fc) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4947703563178e4b : Rule (edge cf8730a5135295691) :=
  labelled_rule cf8730a5135295691 cab09b8411fb99fe2 c504016e2976c850d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @c33f6a052777f8ce8) (by decide) (by decide)

theorem c1bd4be456e269d48 : Universal (edge ca1e37c24fc6af8bb) 16 :=
  by_window ([c932db9c0695c1690, c308a86cd45ecedfb, c0f40b40d6809fd43] : List (Rule (edge ca1e37c24fc6af8bb))).get 16 6 2 (by decide) (by decide)

theorem s6pruned (j e : ℕ) (small : 12+j<19) (enough : s6coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2e18986bb6a172cc) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4c4a4d110704fb74 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c874c0a899e572b25) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce0eec3844226d931 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb9c291210091a131) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c35c9e9fb720e36a1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cd8742887d1c3372a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0a2ff3f05c6b409b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cc9d29e5ad4f189df) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfb12be8e72979c11 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c110d0fac7a9c1682) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cec2aea0380affb3a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cbe16c7ce531463da) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf4b68697c50a2a10 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c227a8f5ab9732029) (by omega)

def c2281a003b7876a86 : Rule (edge c0063e642775367d3) :=
  labelled_rule c0063e642775367d3 ca62d18ca48b3dfa8 c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @c0438b30a0b68fe7b) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def cdae5cd3d734d39b7 : Rule (edge cc9d0cb8a54c65b00) :=
  labelled_rule cc9d0cb8a54c65b00 cf6e31052a120d75e c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1]).get
    2 13 (by exact @c7a9b827b73cf5980) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

theorem cc30eaabc1b575864 : Universal (edge c69f3bb2432dd9561) 10 :=
  by_window ([c50d0f1e7b84d80e3, cd3737df4f0fa082c] : List (Rule (edge c69f3bb2432dd9561))).get 10 2 3 (by decide) (by decide)

def cc148835e9a9eb328 : Rule (edge c2d6c4da6ac8dcdec) :=
  labelled_rule c2d6c4da6ac8dcdec c506505ea77394bb5 c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def cc4e65ea2e5db92de : Rule (edge cb17bdafdc81799c7) :=
  labelled_rule cb17bdafdc81799c7 c4781a4657d72e7b6 c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def c2edb1299f3c08ada : Rule (edge cb17bdafdc81799c7) :=
  labelled_rule cb17bdafdc81799c7 c23c160a343dda29e c78a53794de2c585e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c01191323c02956b9) (by decide) (by decide)

def c5cb86dc5890af2d3 : Rule (edge c938bd8e8bf9f6715) :=
  labelled_rule c938bd8e8bf9f6715 c39922b1b82fd3bdd c3823a93cb9d324ce ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @cef3c927d8bf19fb5) (by decide) (by decide)

theorem cb28be950fbcf4c84 : Universal (edge ccb0101e77b39b984) 14 :=
  by_window ([cf4541cb71490e3be, cc0121636a32907a4] : List (Rule (edge ccb0101e77b39b984))).get 14 5 0 (by decide) (by decide)

theorem c66b682fdcb75905e : Universal (edge c5a892628da37567a) 10 :=
  by_window ([c33853b9500b3ff43, c8552acdee259a53a, ca19e8e92bde72711] : List (Rule (edge c5a892628da37567a))).get 10 3 0 (by decide) (by decide)

theorem cff4f2942cce02dd5 : Universal (edge c055385ce57fec9bc) 12 :=
  by_window ([ca30835f0798f46fb, c248febd71feb43f8] : List (Rule (edge c055385ce57fec9bc))).get 12 0 4 (by decide) (by decide)

def cb820a13a5e7452e3 : Rule (edge cae7bc9e2425e91d0) :=
  labelled_rule cae7bc9e2425e91d0 c506505ea77394bb5 c3823a93cb9d324ce ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cef3c927d8bf19fb5) (by decide) (by decide)

def c73299c193ab5c5b0 : Rule (edge caf24061aaf4b631a) :=
  labelled_rule caf24061aaf4b631a c39922b1b82fd3bdd cb3a865c450b88261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 17 (by exact @c066a270a282d42d0) (by exact @c3e1a5bbf2fcabd85) (by decide) (by decide)

def c68c4f5e9cf0e8e25 : Rule (edge cd0ff8b9cfd17bfc9) :=
  labelled_rule cd0ff8b9cfd17bfc9 c39922b1b82fd3bdd ca64c0c701096c4ad ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10), .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @c1bb268ff14b7f355) (by decide) (by decide)

theorem c9fef090da307012d : Universal (edge c4aea97b39a260247) 16 :=
  by_window ([c9996d577b2c83410, cc57ef3e2553a5d4d] : List (Rule (edge c4aea97b39a260247))).get 16 0 5 (by decide) (by decide)

theorem c454cf944a776781b : Universal (edge c0147f3f776f068bf) 14 :=
  by_window ([c9384a2b86d9b762c, c1802849d94e1dad1] : List (Rule (edge c0147f3f776f068bf))).get 14 0 5 (by decide) (by decide)

def c40bf4715459a16d8 : Rule (edge c7b69021431a5bb19) :=
  labelled_rule c7b69021431a5bb19 c506505ea77394bb5 cb3a865c450b88261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c3e1a5bbf2fcabd85) (by decide) (by decide)

def cebb53b2684b72b40 : Rule (edge cb578b154ffca4c93) :=
  labelled_rule cb578b154ffca4c93 c39922b1b82fd3bdd cb4104d83a7bf9508 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c85abf5b3c733789e) (by decide) (by decide)

def c35442afa3926c624 : Rule (edge cd2b71e5ea85acf40) :=
  labelled_rule cd2b71e5ea85acf40 ca62d18ca48b3dfa8 cb4104d83a7bf9508 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inr (.inl 11)]).get
    4 14 (by exact @c0438b30a0b68fe7b) (by exact @c85abf5b3c733789e) (by decide) (by decide)

def ce851ad5ab544355d : Rule (edge c4eeacf4c40375f8a) :=
  labelled_rule c4eeacf4c40375f8a ca62d18ca48b3dfa8 c1544664b3ca3a48a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10)]).get
    4 13 (by exact @c0438b30a0b68fe7b) (by exact @cdfb83088f8300df2) (by decide) (by decide)

theorem cd5c538e2ec6f897e : Universal (edge c4aaedb00071d6d67) 8 :=
  by_window ([c07fc7ce3a47dd3d7, c724b99b23fdb8dcb] : List (Rule (edge c4aaedb00071d6d67))).get 8 0 4 (by decide) (by decide)

def cabf2c8032bbac570 : Rule (edge ca4a2bdaf966b5c6f) :=
  labelled_rule ca4a2bdaf966b5c6f c318e866e782d32cc ccb075213b30108c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @c2a7201ed03bed864) (by decide) (by decide)

theorem c9f1c7b23e3c54f8b : Universal (edge c9e92f104b09999a6) 8 :=
  LeafCertificates.relabel c9e92f104b09999a6 c3165e793cc359389 ([1, 0, 3, 4, 5, 6, 2]).get true (by decide) (by decide) (by exact @c60b695e6a2a53ae8) (by decide)

theorem c44e3d8374748f241 : Universal (edge cfd6e3ff75ea623d1) 12 :=
  LeafCertificates.relabel cfd6e3ff75ea623d1 cef1ba6dc66b9d0e9 ([5, 0, 7, 8, 9, 2, 1, 3, 4, 6]).get true (by decide) (by decide) (by exact @cc8246749a8c928bd) (by decide)

def c69e9001a010cee2a : Rule (edge c607a884cafc2fb48) :=
  labelled_rule c607a884cafc2fb48 c506505ea77394bb5 c1544664b3ca3a48a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cdfb83088f8300df2) (by decide) (by decide)

theorem c3e34788b5379dc6b : Universal (edge c2267d47eaa49385a) 10 :=
  combine_pieces c2267d47eaa49385a ccb075213b30108c0 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @c2a7201ed03bed864) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cad1893a24c5cf8ff : Rule (edge c031fa773b544c249) :=
  labelled_rule c031fa773b544c249 c506505ea77394bb5 cb4104d83a7bf9508 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c85abf5b3c733789e) (by decide) (by decide)

def cbd904bc78d5cdc5c : Rule (edge ccf6b599e82720d90) :=
  labelled_rule ccf6b599e82720d90 c39922b1b82fd3bdd c4ef52e51f5de6404 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 16 (by exact @c066a270a282d42d0) (by exact @c003b962b4c24ec72) (by decide) (by decide)

def c6e8a4b787db86893 : Rule (edge cddfaa4c025573be2) :=
  labelled_rule cddfaa4c025573be2 ca62d18ca48b3dfa8 c4ef52e51f5de6404 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inr (.inl 11), .inr (.inl 12)]).get
    4 16 (by exact @c0438b30a0b68fe7b) (by exact @c003b962b4c24ec72) (by decide) (by decide)

def c7950a1ca2a79b474 : Rule (edge c9600e77c83bb3bb4) :=
  labelled_rule c9600e77c83bb3bb4 ca62d18ca48b3dfa8 c5b8da2a8d3764f40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
    4 15 (by exact @c0438b30a0b68fe7b) (by exact @c627ebdf5f12af119) (by decide) (by decide)

def c8c0bb28cd3773992 : Rule (edge cbfe325657016cc90) :=
  labelled_rule cbfe325657016cc90 c506505ea77394bb5 c4ef52e51f5de6404 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c003b962b4c24ec72) (by decide) (by decide)

theorem c89626ed476ad41e4 : Universal (edge cc273e4252605dfde) 12 :=
  combine_pieces cc273e4252605dfde c1cf5b1ec8ad8fc58 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    12 1 (by exact @c60530594dc3b2608) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ca6a325bdb7d22871 : Universal (edge cdee13f02b5aaa1be) 17 :=
  LeafCertificates.relabel cdee13f02b5aaa1be cda52b6b0a9f47604 ([0, 7, 8, 9, 10, 11, 12, 1, 3, 4, 5, 2, 6]).get true (by decide) (by decide) (by exact @cf7a89301fd3df969) (by decide)

def cb3fba547e3fd8a54 : Rule (edge c20517e386eb6972d) :=
  labelled_rule c20517e386eb6972d c1fbf6d32ad0cb882 c05676e477ead01d5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1]).get
    2 13 (by exact @cb9ea8b28f7e03af2) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def c4158b22ae9725948 : Rule (edge c37596ef27bac9591) :=
  labelled_rule c37596ef27bac9591 c6908af8c87dfe9b6 c05676e477ead01d5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def c09319be51a90ea9b : Rule (edge c0c59805b8fe1411d) :=
  labelled_rule c0c59805b8fe1411d c3e2c7fa60d5aaeb4 c05676e477ead01d5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def cf830484a556df8a2 : Rule (edge cd78db94fea1a59e7) :=
  labelled_rule cd78db94fea1a59e7 ce9a9fe1773e586bb c05676e477ead01d5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def ccd3d5e24bbd7d91a : Rule (edge c1c2df4e77f9085c2) :=
  labelled_rule c1c2df4e77f9085c2 c21d6b4b6e2e72874 c05676e477ead01d5 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def cf783ffeca6715700 : Rule (edge ce677a5f2b47fd699) :=
  labelled_rule ce677a5f2b47fd699 c7f26bb9220e70106 c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def cee9d8f820351f328 : Rule (edge c6a19cc5c958ef656) :=
  labelled_rule c6a19cc5c958ef656 c39922b1b82fd3bdd c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def ca685cfd3ae4dd0e2 : Rule (edge ca3322ddf9a521679) :=
  labelled_rule ca3322ddf9a521679 cab09b8411fb99fe2 c05676e477ead01d5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @c81b3a7955cdf5424) (by decide) (by decide)

def c70876495b42c3886 : Rule (edge cb5e1a7131de6701f) :=
  labelled_rule cb5e1a7131de6701f c506505ea77394bb5 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c861600244fd3676d : Rule (edge cca7317c7609d3f9a) :=
  labelled_rule cca7317c7609d3f9a c6908af8c87dfe9b6 c4e3428bba522ac19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c28f6313099a39e00 : Rule (edge c4e4e0a1e03da7379) :=
  labelled_rule c4e4e0a1e03da7379 c3e2c7fa60d5aaeb4 c4e3428bba522ac19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c72df585257507deb : Rule (edge c6a11eff38a189cb9) :=
  labelled_rule c6a11eff38a189cb9 ce9a9fe1773e586bb c4e3428bba522ac19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c91aadbf66139ba6a : Rule (edge c95f282e37bf27434) :=
  labelled_rule c95f282e37bf27434 c21d6b4b6e2e72874 c4e3428bba522ac19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def cae91ac3f58d854f6 : Rule (edge c05eed4704eca4655) :=
  labelled_rule c05eed4704eca4655 c66fe8c4eedcf99b7 c4e3428bba522ac19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def cce404dc8996b1df4 : Rule (edge c8ee1b251b136af15) :=
  labelled_rule c8ee1b251b136af15 c7fad7dbefe3c57fe c4e3428bba522ac19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c1219b9365f5d301c : Rule (edge cd750eea381e97f3d) :=
  labelled_rule cd750eea381e97f3d c39922b1b82fd3bdd c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c7b95b3a9bb9008ac : Rule (edge c3d6d71c16ffb0ae2) :=
  labelled_rule c3d6d71c16ffb0ae2 c39922b1b82fd3bdd cfdf9afd738369538 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c4a75a99446309ffa) (by decide) (by decide)

theorem c31d0b8999bbc319e : Universal (edge c978c80bfdc313875) 6 :=
  by_window ([ccac12d5d3f8d8a89, c4e7466317b11de70, cf0bbddbe7fe07bd4] : List (Rule (edge c978c80bfdc313875))).get 6 0 3 (by decide) (by decide)

def c3eb08d2a8e38db56 : Rule (edge c39afaebc3999e4c2) :=
  labelled_rule c39afaebc3999e4c2 c46e304326494c8e2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c7b36f08c22f8bc0f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c596150f78604c994 : Rule (edge ca72d3b6827406906) :=
  labelled_rule ca72d3b6827406906 cf6e31052a120d75e ced9016732b54980d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 11 (by exact @c7a9b827b73cf5980) (by exact @c6b3d5ae4b80dd313) (by decide) (by decide)

def c4a4187848196a90e : Rule (edge ced6eb7352d75cc33) :=
  labelled_rule ced6eb7352d75cc33 ca62d18ca48b3dfa8 ced9016732b54980d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 11 (by exact @c0438b30a0b68fe7b) (by exact @c6b3d5ae4b80dd313) (by decide) (by decide)

def c2362582372fa0668 : Rule (edge c460e0f63b9e6fda4) :=
  labelled_rule c460e0f63b9e6fda4 c506505ea77394bb5 cfdf9afd738369538 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c4a75a99446309ffa) (by decide) (by decide)

theorem s8r1t0 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 1 0) 32 :=
  SingleCatalog.placed _ c524360e8adbea85e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c82bedba1b0220d26) (by decide)

theorem s8r2t0 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 2 0) 34 :=
  SingleCatalog.placed _ c925f694523907915 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c97fb5e6b429185df) (by decide)

def cd06b055b88ec7224 : Rule (edge cae874f234992df7c) :=
  labelled_rule cae874f234992df7c c7117a70d9d2704e7 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @cb45e006870120d03) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdb397b5e8567e565 : Rule (edge cacd85bb0b8b486dc) :=
  labelled_rule cacd85bb0b8b486dc c69d8d0d152c89ee5 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c0ec30ceeb9122008 : Rule (edge cd564f6de9899d97e) :=
  labelled_rule cd564f6de9899d97e c014a5221047c15a2 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c5b9c50342d5681da : Rule (edge c11015b07ac8e15b6) :=
  labelled_rule c11015b07ac8e15b6 cab09b8411fb99fe2 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 13 (by exact @c30a81c0e10b8ef08) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c48b64e7c2b8406f4 : Rule (edge caa1a5272e3e1e791) :=
  labelled_rule caa1a5272e3e1e791 ca282e1e1c9e3dbd2 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 13 (by exact @cc5ecbedd8b054a9b) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def cecb056360f5d4efb : Rule (edge c1e9ea36f37ef6f71) :=
  labelled_rule c1e9ea36f37ef6f71 c7ee418bb889beef0 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @cb03968306f208b9c) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def cdf24e9f6587de600 : Rule (edge c21476f6ec949543e) :=
  labelled_rule c21476f6ec949543e c52f71ffa3a6dcd08 c4e3428bba522ac19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 13 (by exact @cbfca1ddaeeb0cd98) (by exact @c3bd25ea0f722963d) (by decide) (by decide)

def c629e1053902fd8af : Rule (edge cd5116df07d1405f3) :=
  labelled_rule cd5116df07d1405f3 cff45595defe678a4 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cd4d07b2ecf49f0d8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce7239fa65acf9851 : Rule (edge c18c3f6503bb226fc) :=
  labelled_rule c18c3f6503bb226fc ca2d3676af074cf83 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c7a859c050ff8c2b6) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c9171de56dcf1cab3 : PortOrder.Rule (edge cf6541d7024222bf3) :=
  PortOrder.labelled cf6541d7024222bf3 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf6541d7024222bf3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c85653545d5a04f9e : PortOrder.Rule (edge c4a51f3cc7a729175) :=
  PortOrder.labelled c4a51f3cc7a729175 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4a51f3cc7a729175.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce53dbd5099375142 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6ddcf0432ac908d8 : PortOrder.Rule (edge c884a99ac43df9c33) :=
  PortOrder.labelled c884a99ac43df9c33 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c884a99ac43df9c33.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd ce53dbd5099375142 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb3764678a16e33c8 : PortOrder.Rule (edge c8f1fbca319019d84) :=
  PortOrder.labelled c8f1fbca319019d84 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8f1fbca319019d84.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e ce53dbd5099375142 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c70cb0de59875e238 : PortOrder.Rule (edge cd78bc39e663d2a45) :=
  PortOrder.labelled cd78bc39e663d2a45 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd78bc39e663d2a45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ce53dbd5099375142 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4f36d53b52424ee2 : PortOrder.Rule (edge c74dd0948570bbbd9) :=
  PortOrder.labelled c74dd0948570bbbd9 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c74dd0948570bbbd9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ce53dbd5099375142 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c516f44b5e227ccc9 : PortOrder.Rule (edge c5c15c5f368f55f6d) :=
  PortOrder.labelled c5c15c5f368f55f6d (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5c15c5f368f55f6d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb ce53dbd5099375142 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3e79cad1cd93c5cf : PortOrder.Rule (edge c58bbadf0c767971b) :=
  PortOrder.labelled c58bbadf0c767971b (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e ce53dbd5099375142 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c58bbadf0c767971b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e ce53dbd5099375142 c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c568f3eeaaee4e618 : PortOrder.Rule (edge ccf3d6688d8d1faec) :=
  PortOrder.labelled ccf3d6688d8d1faec (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccf3d6688d8d1faec.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cee3e8bde29976718 : PortOrder.Rule (edge ccf3d6688d8d1faec) :=
  PortOrder.labelled ccf3d6688d8d1faec (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    cc0fc771de6f09444 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccf3d6688d8d1faec.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (cc0fc771de6f09444 e.1) (cc0fc771de6f09444 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c81afb323960f8130 : PortOrder.Rule (edge ca39bc7584e9e30d7) :=
  PortOrder.labelled ca39bc7584e9e30d7 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf56545ed6ee87023 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cf56545ed6ee87023 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cfa4b2bf83dd9b1f0) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca39bc7584e9e30d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf56545ed6ee87023 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c86ea94a35198b777 : PortOrder.Rule (edge ca39bc7584e9e30d7) :=
  PortOrder.labelled ca39bc7584e9e30d7 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c629ea0ade94fd5d8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca39bc7584e9e30d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (c629ea0ade94fd5d8 e.1) (c629ea0ade94fd5d8 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf0b1948a2f323cbf : PortOrder.Rule (edge c9ff3e00c59d3442b) :=
  PortOrder.labelled c9ff3e00c59d3442b (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c506bd7a6b0ced382 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c506bd7a6b0ced382 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c06d93ce66a1f9c2c) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ff3e00c59d3442b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c506bd7a6b0ced382 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca76557a70445954a : PortOrder.Rule (edge c9ff3e00c59d3442b) :=
  PortOrder.labelled c9ff3e00c59d3442b (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c20d2d55bc97abfc6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ff3e00c59d3442b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (c20d2d55bc97abfc6 e.1) (c20d2d55bc97abfc6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb8f9c35e06c0595c : PortOrder.Rule (edge c6c7f733bcac66213) :=
  PortOrder.labelled c6c7f733bcac66213 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c139d03ee0b4bca02 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c139d03ee0b4bca02 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c799235c1e2af230a) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6c7f733bcac66213.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c139d03ee0b4bca02 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c33d4a33eee4dca30 : PortOrder.Rule (edge c6c7f733bcac66213) :=
  PortOrder.labelled c6c7f733bcac66213 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    caab46ac742a48dd2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6c7f733bcac66213.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (caab46ac742a48dd2 e.1) (caab46ac742a48dd2 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2f8ceac234a8d908 : PortOrder.Rule (edge c59f25d7394fee9d4) :=
  PortOrder.labelled c59f25d7394fee9d4 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbfb9dc90a76091e0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbfb9dc90a76091e0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6b85abaf7c865ac2) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c59f25d7394fee9d4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbfb9dc90a76091e0 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2f98f4c5ee137db2 : PortOrder.Rule (edge c59f25d7394fee9d4) :=
  PortOrder.labelled c59f25d7394fee9d4 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c91b65e92209728d8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c59f25d7394fee9d4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (c91b65e92209728d8 e.1) (c91b65e92209728d8 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c2a0b4ad7b78135ad : Universal (edge c179ec7498f40ba15) 17 :=
  combine_pieces c179ec7498f40ba15 cc41115d31640a09c c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c531d89ddfd732936) (by exact @c7d837ab78259280f) (by decide) (by decide)

noncomputable def c7b3cffaf52e65d7d : PortOrder.Rule (edge c57c489cb79b292f2) :=
  PortOrder.labelled c57c489cb79b292f2 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    cac97712854386552 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c57c489cb79b292f2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (cac97712854386552 e.1) (cac97712854386552 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc32d69cf44068235 : PortOrder.Rule (edge ccc97d45b318aab76) :=
  PortOrder.labelled ccc97d45b318aab76 (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    ca93603d9853213ae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccc97d45b318aab76.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 ce53dbd5099375142 c506505ea77394bb5) p)) (ca93603d9853213ae e.1) (ca93603d9853213ae e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbf27c104ec9dde58 : PortOrder.Rule (edge c525d1d461694922b) :=
  PortOrder.labelled c525d1d461694922b (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3fbf778d0786516b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3fbf778d0786516b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ccdb0585be39a4033) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c525d1d461694922b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3fbf778d0786516b c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2e7a18fae523c387 : PortOrder.Rule (edge c525d1d461694922b) :=
  PortOrder.labelled c525d1d461694922b (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c23feff7aacc8a41e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c525d1d461694922b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) p)) (c23feff7aacc8a41e e.1) (c23feff7aacc8a41e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c16949f5f79fe0873 : PortOrder.Rule (edge ce3b990b2ac957295) :=
  PortOrder.labelled ce3b990b2ac957295 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7e8b5f5cbbb3148d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7e8b5f5cbbb3148d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc2f186eb0857f0dc) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce3b990b2ac957295.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7e8b5f5cbbb3148d c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccd334dedff04b39b : PortOrder.Rule (edge ce3b990b2ac957295) :=
  PortOrder.labelled ce3b990b2ac957295 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c8c0c4511cfc19abb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce3b990b2ac957295.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) p)) (c8c0c4511cfc19abb e.1) (c8c0c4511cfc19abb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c10fc5edf42775962 : PortOrder.Rule (edge cf6c7369cfc391561) :=
  PortOrder.labelled cf6c7369cfc391561 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf2b4fe7c17995d1b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cf2b4fe7c17995d1b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb54159f35f6695aa) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf6c7369cfc391561.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf2b4fe7c17995d1b c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c399fda5fcde80fe8 : PortOrder.Rule (edge cf6c7369cfc391561) :=
  PortOrder.labelled cf6c7369cfc391561 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c2b68b89eb7333d3f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf6c7369cfc391561.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) p)) (c2b68b89eb7333d3f e.1) (c2b68b89eb7333d3f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf855be2918a437f4 : PortOrder.Rule (edge c723139187d514644) :=
  PortOrder.labelled c723139187d514644 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c00e124c23d3aefd5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c00e124c23d3aefd5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c05fe8e95d4cba7b2) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c723139187d514644.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c00e124c23d3aefd5 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7ac4c1a13c3db636 : PortOrder.Rule (edge c723139187d514644) :=
  PortOrder.labelled c723139187d514644 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c3bbbd624604789ff (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c723139187d514644.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) p)) (c3bbbd624604789ff e.1) (c3bbbd624604789ff e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c871df876a333b9d7 : PortOrder.Rule (edge c2191cce1977f4a66) :=
  PortOrder.labelled c2191cce1977f4a66 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c9ddae77dac50d9dd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2191cce1977f4a66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 ce53dbd5099375142 c506505ea77394bb5) p)) (c9ddae77dac50d9dd e.1) (c9ddae77dac50d9dd e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf7f6e1f9bc7b83db : PortOrder.Rule (edge c800929de5591588b) :=
  PortOrder.labelled c800929de5591588b (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c66bc1ddcd9559a2e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c66bc1ddcd9559a2e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb58abc78f39d7ae5) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c800929de5591588b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c66bc1ddcd9559a2e c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1560369700467655 : PortOrder.Rule (edge c800929de5591588b) :=
  PortOrder.labelled c800929de5591588b (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c3e2689b6a8442b32 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c800929de5591588b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) p)) (c3e2689b6a8442b32 e.1) (c3e2689b6a8442b32 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c052d1896d9180601 : PortOrder.Rule (edge c56ebf14cf02eae5e) :=
  PortOrder.labelled c56ebf14cf02eae5e (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0e21b24fc48c7e65 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c0e21b24fc48c7e65 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c26db5f3ed9c1dfc7) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56ebf14cf02eae5e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0e21b24fc48c7e65 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c65c5a97593e59cb3 : PortOrder.Rule (edge c56ebf14cf02eae5e) :=
  PortOrder.labelled c56ebf14cf02eae5e (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c59a0fda52ed0dbd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56ebf14cf02eae5e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) p)) (c59a0fda52ed0dbd0 e.1) (c59a0fda52ed0dbd0 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5a9a8fdda37913c2 : PortOrder.Rule (edge c8b3d05f9bc04a5ea) :=
  PortOrder.labelled c8b3d05f9bc04a5ea (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb02f718d7f1809b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbb02f718d7f1809b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc7087287e2ebc48c) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8b3d05f9bc04a5ea.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb02f718d7f1809b c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cad3c9b3097f98adb : PortOrder.Rule (edge c8b3d05f9bc04a5ea) :=
  PortOrder.labelled c8b3d05f9bc04a5ea (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    c8abb6d195fd917c1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8b3d05f9bc04a5ea.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc ce53dbd5099375142 c506505ea77394bb5) p)) (c8abb6d195fd917c1 e.1) (c8abb6d195fd917c1 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c431493dec9313d58 : PortOrder.Rule (edge c7f526578630fdee9) :=
  PortOrder.labelled c7f526578630fdee9 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb51183791921b3c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbb51183791921b3c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c621dab49bddb5cfe) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f526578630fdee9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb51183791921b3c c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cefab0ca9779d445d : PortOrder.Rule (edge c7f526578630fdee9) :=
  PortOrder.labelled c7f526578630fdee9 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 ce53dbd5099375142 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 ce53dbd5099375142 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c5441ab5031a13c12) (by exact @c7227043c9b76d235))
    cfaccca23526c6558 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f526578630fdee9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 ce53dbd5099375142 c506505ea77394bb5) p)) (cfaccca23526c6558 e.1) (cfaccca23526c6558 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c17b3fff311105da5 : Rule (edge cdc72c5d2f5cf6419) :=
  labelled_rule cdc72c5d2f5cf6419 c78d47a8e9917fd50 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c462e98bd8a448914 : Rule (edge c8c8f88694943db2d) :=
  labelled_rule c8c8f88694943db2d c5b2427cc007e3941 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cf1277f59bdf38bbf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc8c33793b5d3e23c : Rule (edge cdd77cdd4abde72c8) :=
  labelled_rule cdd77cdd4abde72c8 caa4a918809db4dc3 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cdcea6d2eac607086) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c53fb21f54be5d977 : PortOrder.Rule (edge cd1d313a9f48c43b9) :=
  PortOrder.labelled cd1d313a9f48c43b9 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd1d313a9f48c43b9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c78d47a8e9917fd50 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce1c4c3fd952ae71c : PortOrder.Rule (edge c3b24c08fbdf3b9c5) :=
  PortOrder.labelled c3b24c08fbdf3b9c5 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3b24c08fbdf3b9c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c78d47a8e9917fd50 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca632015a6133f229 : PortOrder.Rule (edge c3564e8a2ff90d1e2) :=
  PortOrder.labelled c3564e8a2ff90d1e2 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3564e8a2ff90d1e2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c78d47a8e9917fd50 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb4ff76125d1b9948 : PortOrder.Rule (edge c7c5cfcdfb444ed7e) :=
  PortOrder.labelled c7c5cfcdfb444ed7e (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7c5cfcdfb444ed7e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c78d47a8e9917fd50 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c84fb2153394c5cce : PortOrder.Rule (edge c924c6905200f49b6) :=
  PortOrder.labelled c924c6905200f49b6 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c924c6905200f49b6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c78d47a8e9917fd50 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cce69e37820841500 : PortOrder.Rule (edge c6a2505fd8347b53d) :=
  PortOrder.labelled c6a2505fd8347b53d (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c27f5d0888828a199 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a2505fd8347b53d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c27f5d0888828a199 c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c95f7fa67a43b10cf : PortOrder.Rule (edge c6a2505fd8347b53d) :=
  PortOrder.labelled c6a2505fd8347b53d (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6a2505fd8347b53d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9322a9ffc01abcc9 : PortOrder.Rule (edge c74a89c2130a2cebe) :=
  PortOrder.labelled c74a89c2130a2cebe (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb05ad0c67a07c176 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb05ad0c67a07c176 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce7cb31f3a37bc9d1) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c74a89c2130a2cebe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb05ad0c67a07c176 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7f042a9abddaeff9 : PortOrder.Rule (edge c74a89c2130a2cebe) :=
  PortOrder.labelled c74a89c2130a2cebe (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c359873a4c135748c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c74a89c2130a2cebe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c359873a4c135748c e.1) (c359873a4c135748c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc94fcaeb0d6dc491 : PortOrder.Rule (edge c0533278434fd05f6) :=
  PortOrder.labelled c0533278434fd05f6 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c343530a9fa0d6937 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c343530a9fa0d6937 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c690dce94fdcf599e) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0533278434fd05f6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c343530a9fa0d6937 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca7a153950851b71a : PortOrder.Rule (edge c0533278434fd05f6) :=
  PortOrder.labelled c0533278434fd05f6 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c37acdaefb315426a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0533278434fd05f6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c37acdaefb315426a e.1) (c37acdaefb315426a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf5c1dfbb18cc9cb2 : PortOrder.Rule (edge c95fd789c73e6c4f5) :=
  PortOrder.labelled c95fd789c73e6c4f5 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2cafa5c2707eb2bb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2cafa5c2707eb2bb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce2468cc58c322171) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c95fd789c73e6c4f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2cafa5c2707eb2bb c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdfc3549dd785fae5 : PortOrder.Rule (edge c95fd789c73e6c4f5) :=
  PortOrder.labelled c95fd789c73e6c4f5 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c27fdfe6dc3d74611 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c95fd789c73e6c4f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c27fdfe6dc3d74611 e.1) (c27fdfe6dc3d74611 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb6c0a03226a61e8a : PortOrder.Rule (edge ce8f620db5965659d) :=
  PortOrder.labelled ce8f620db5965659d (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5d50a88e93b6b2cd c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5d50a88e93b6b2cd c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7d7dc2af7230a590) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8f620db5965659d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5d50a88e93b6b2cd c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c66fd5d8aeed3d24f : PortOrder.Rule (edge ce8f620db5965659d) :=
  PortOrder.labelled ce8f620db5965659d (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c1595ab535598e004 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8f620db5965659d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c1595ab535598e004 e.1) (c1595ab535598e004 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def caf8251dfd692d005 : PortOrder.Rule (edge c0ef42ca3694f29f9) :=
  PortOrder.labelled c0ef42ca3694f29f9 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc9918a81ea163407 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc9918a81ea163407 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c1108e7ff2f849037) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0ef42ca3694f29f9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc9918a81ea163407 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c21092fb519fdbe24 : PortOrder.Rule (edge c0ef42ca3694f29f9) :=
  PortOrder.labelled c0ef42ca3694f29f9 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0ef42ca3694f29f9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c541ce2f8f5230418 : PortOrder.Rule (edge c6d63455a57197dee) :=
  PortOrder.labelled c6d63455a57197dee (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c31e4c9a5122f5eeb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c31e4c9a5122f5eeb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce2c3791a3666591a) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6d63455a57197dee.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c31e4c9a5122f5eeb c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c83ed66eafd2d253f : PortOrder.Rule (edge c6d63455a57197dee) :=
  PortOrder.labelled c6d63455a57197dee (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    ca44f9bdfcec4f609 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6d63455a57197dee.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5) p)) (ca44f9bdfcec4f609 e.1) (ca44f9bdfcec4f609 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c30a9bebe6722af31 : PortOrder.Rule (edge c7aa7baec3b9ea8af) :=
  PortOrder.labelled c7aa7baec3b9ea8af (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c99764c077985db3a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c99764c077985db3a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c08ceb1db493ed678) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7aa7baec3b9ea8af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c99764c077985db3a c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc308eab9be691547 : PortOrder.Rule (edge c7aa7baec3b9ea8af) :=
  PortOrder.labelled c7aa7baec3b9ea8af (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c74518037297dbe4a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7aa7baec3b9ea8af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c78d47a8e9917fd50 c506505ea77394bb5) p)) (c74518037297dbe4a e.1) (c74518037297dbe4a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6e24c4a05bfea575 : PortOrder.Rule (edge ce3d354c138ba9da7) :=
  PortOrder.labelled ce3d354c138ba9da7 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c78d47a8e9917fd50 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c78d47a8e9917fd50 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @caed3f8a6bd319c76) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce3d354c138ba9da7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c78d47a8e9917fd50 c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c384d8f7a109f3eb4 : Rule (edge c45e22c9961d0b44b) :=
  labelled_rule c45e22c9961d0b44b c506505ea77394bb5 c0bbc4b8a69525a36 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c260f04a4708402f7) (by decide) (by decide)

noncomputable def cef3e74182276a0a6 : PortOrder.Rule (edge c160cdfa81d2812f6) :=
  PortOrder.labelled c160cdfa81d2812f6 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c160cdfa81d2812f6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8b65bdf1566f3b77 : PortOrder.Rule (edge ccd912e9f64b84113) :=
  PortOrder.labelled ccd912e9f64b84113 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c27f5d0888828a199 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccd912e9f64b84113.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c27f5d0888828a199 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c809396792ff69eea : PortOrder.Rule (edge cb13e5202c536c143) :=
  PortOrder.labelled cb13e5202c536c143 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c27f5d0888828a199 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb13e5202c536c143.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c27f5d0888828a199 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c83f9d70bd38c9ab8 : PortOrder.Rule (edge c737ef8019f92b6b7) :=
  PortOrder.labelled c737ef8019f92b6b7 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c27f5d0888828a199 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c737ef8019f92b6b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c27f5d0888828a199 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd090b7ddb0e2426b : PortOrder.Rule (edge c49a5bc18cccad98f) :=
  PortOrder.labelled c49a5bc18cccad98f (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c27f5d0888828a199 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c49a5bc18cccad98f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c27f5d0888828a199 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s12r0t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true 0 0) 30 :=
  SingleCatalog.placed _ c9bf4c81222ac0f5a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ccb25e0c693205eb4) (by decide)

theorem c945b587d7939dc0a : Universal (edge cbe62825f1a88a9b2) 17 :=
  combine_pieces cbe62825f1a88a9b2 c7f26bb9220e70106 c27f5d0888828a199 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c6bce324a84cd929f) (by decide) (by decide)

def c65f4bfaad5061450 : Rule (edge c6a813629ee11dfd2) :=
  labelled_rule c6a813629ee11dfd2 c506505ea77394bb5 cc1476f686dd7b759 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c75d96f28450e140f) (by decide) (by decide)

def c53e11d3693aef449 : Rule (edge c809039c9b383bff1) :=
  labelled_rule c809039c9b383bff1 c0ebc8da2b5a41e6c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c7c78b6f2f33db192) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c132e1fd76e68e486 : Universal (edge cbddc3424d26a0cc1) 15 :=
  by_window ([cb6b513d545d69f8f, c6e9bc1975f600df6, cf60d9e7f73512fef] : List (Rule (edge cbddc3424d26a0cc1))).get 15 1 7 (by decide) (by decide)

theorem c9b488b6993484434 : Universal (edge cce23e06ab78e5a3c) 18 :=
  combine_pieces cce23e06ab78e5a3c c7517c4eb6b9365ab c27f5d0888828a199 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c6bce324a84cd929f) (by decide) (by decide)

theorem ce2a95e056d7eaa5d : Universal (edge c98dc45f0116ddbf2) 10 :=
  LeafCertificates.relabel c98dc45f0116ddbf2 c46e304326494c8e2 ([1, 2, 3, 4, 7, 0, 8, 5, 6]).get false (by decide) (by decide) (by exact @c7b36f08c22f8bc0f) (by decide)

def cb5c56506cb33e774 : Rule (edge c9b69001e65db2319) :=
  labelled_rule c9b69001e65db2319 ce30968c120de709b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c181bf6972470dbad) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c15ed601cf0bf9a08 : Rule (edge c585c15bac3680d99) :=
  labelled_rule c585c15bac3680d99 c529bb8597f8d5713 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @c5b9f08abe4b100c2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cada3e6b53e8087f5 : Universal (edge c2fdafbb5e313fc9a) 19 :=
  combine_pieces c2fdafbb5e313fc9a c69d8d0d152c89ee5 c27f5d0888828a199 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @cc9f72d394a53c4be) (by exact @c6bce324a84cd929f) (by decide) (by decide)

theorem c6b6d77a3a7fa65e5 : Universal (edge c83ff3929a3dc0067) 19 :=
  by_window ([c9860e7b43106b173, c50663af6627dcc32] : List (Rule (edge c83ff3929a3dc0067))).get 19 3 7 (by decide) (by decide)

def c0c1084a522c02e92 : Rule (edge c840680501d85e61d) :=
  labelled_rule c840680501d85e61d cb87bc0e09dda1d57 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @cbb8f7a8fe653bd86) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cacd96531084c41ba : Universal (edge cfa4eb31b5252da66) 12 :=
  LeafCertificates.relabel cfa4eb31b5252da66 cb87bc0e09dda1d57 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cbb8f7a8fe653bd86) (by decide)

theorem cd7286b686ba16ae5 : Universal (edge cb8758807ca64094d) 17 :=
  combine_pieces cb8758807ca64094d cab09b8411fb99fe2 c27f5d0888828a199 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4]).get
    7 12 (by exact @c30a81c0e10b8ef08) (by exact @c6bce324a84cd929f) (by decide) (by decide)

def cc21fa2d21b89fa56 : Rule (edge c89a72cc6f1cdfcbc) :=
  labelled_rule c89a72cc6f1cdfcbc cae4f4937a4c9026d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c315f0fbf89618051) (by exact @c7227043c9b76d235) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

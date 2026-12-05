import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x05
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c87b8c6e3ebc51495 : Rule (edge cabb41a9a5cfefbea) :=
  labelled_rule cabb41a9a5cfefbea c333a878e83ea8d96 c4cf93a8dd7c6df2c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2]).get
    3 14 (by exact @c23283b870e88006f) (by exact @cd89958b7c9a9e5e1) (by decide) (by decide)

def c8ceb71c0b2c5c0e5 : Rule (edge c5b75f3d84a4dda32) :=
  labelled_rule c5b75f3d84a4dda32 c506505ea77394bb5 c20f0100bc684f287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cfd281a1c969b2541) (by decide) (by decide)

def c454e1f2dad358700 : Rule (edge c52e69f9f4d98023e) :=
  labelled_rule c52e69f9f4d98023e c318e866e782d32cc c20f0100bc684f287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @cdc2b1b079392c4a9) (by exact @cfd281a1c969b2541) (by decide) (by decide)

def c85a5e992ba442c90 : Rule (edge c6c3b824042f3e7ea) :=
  labelled_rule c6c3b824042f3e7ea c4781a4657d72e7b6 c20f0100bc684f287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @cfd281a1c969b2541) (by decide) (by decide)

theorem ce2759c8ca2c482fe : Universal (edge cf57fbea96ae998c5) 18 :=
  combine_pieces cf57fbea96ae998c5 c7f26bb9220e70106 c409d08d666f06461 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @cd37f06cd609bf2e2) (by decide) (by decide)

def c1571113f4f5342b3 : Rule (edge c6c0359ca56061e56) :=
  labelled_rule c6c0359ca56061e56 c333a878e83ea8d96 ca03248a2d15b313f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c3079ad78793b5a17) (by decide) (by decide)

def c0b9b465269135833 : Rule (edge c2081be6c3342476f) :=
  labelled_rule c2081be6c3342476f c28f1f39cb43e432e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cd7ff44fb14d13de4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c54b69b66e555c588 : Rule (edge c4de90a82d80b9d72) :=
  labelled_rule c4de90a82d80b9d72 c333a878e83ea8d96 cca3743b3f2c209eb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c49a426a180af1ffc) (by decide) (by decide)

def c5ad9ffb9f383a612 : Rule (edge c99004f9348fd168a) :=
  labelled_rule c99004f9348fd168a c318e866e782d32cc cca3743b3f2c209eb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c49a426a180af1ffc) (by decide) (by decide)

theorem cff904f73001332e3 : Universal (edge c5a5bdb3048657c04) 18 :=
  combine_pieces c5a5bdb3048657c04 c7517c4eb6b9365ab c1837c99865270442 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c5e44961ea6a3544a) (by decide) (by decide)

theorem c12ec352a68cde960 : Universal (edge c62df69978d9a2812) 17 :=
  by_window ([c470693dfe44d1c80, cbe7e6ca976c83844] : List (Rule (edge c62df69978d9a2812))).get 17 1 7 (by decide) (by decide)

def c085f0d3bc44c74c0 : Rule (edge cb91d511b029a6c10) :=
  labelled_rule cb91d511b029a6c10 c23c160a343dda29e c20f0100bc684f287 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @cfd281a1c969b2541) (by decide) (by decide)

theorem c65ee1087b403c39a : Universal (edge c37ceba3664224f8d) 15 :=
  LeafCertificates.relabel c37ceba3664224f8d c2d130bf4ea88cfed ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9]).get false (by decide) (by decide) (by exact @c6d32b1fbc2ceed17) (by decide)

def c9e658be6969f93b5 : Rule (edge cdde744e918143bc0) :=
  labelled_rule cdde744e918143bc0 c506505ea77394bb5 ca637e4ebf1ace347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c556bda51c9268fc3) (by decide) (by decide)

theorem c120bc3aae040a387 : Universal (edge c053d872ca44ed434) 11 :=
  combine_pieces c053d872ca44ed434 c4fa2a0c1e317517c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @c3728ca270fb53e05) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cab5317fd99f21449 : Rule (edge cc4fa8f2c15883cef) :=
  labelled_rule cc4fa8f2c15883cef c506505ea77394bb5 ca637e4ebf1ace347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c556bda51c9268fc3) (by decide) (by decide)

theorem c04cecbc209e55ca4 : Universal (edge c7c32ddf77e61a2a8) 18 :=
  by_window ([c111bd5fb6e7744ed, c504ee0e1eb96b756] : List (Rule (edge c7c32ddf77e61a2a8))).get 18 9 0 (by decide) (by decide)

def c57fd9af4dbfd726b : Rule (edge cff12728bfa6cff1c) :=
  labelled_rule cff12728bfa6cff1c c506505ea77394bb5 c3a18ce50715ee6a2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c2df6a367248d609f) (by decide) (by decide)

def cd8fc320fc7dae9ae : Rule (edge ce493616a96b7eb99) :=
  labelled_rule ce493616a96b7eb99 c1d05a7990471ed73 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @c95227c4c56f1d021) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cf1c4737038e17f2d : Universal (edge c6ffa42808b5665d2) 22 :=
  ScoreSeed.by_scores ([cf3b27b8f7710da29, c648217c8c894cd35, cbb0b3e27a524985e] : List (Rule (edge c6ffa42808b5665d2))).get 22 9 11 (by decide) c76665c6f91d78e9c

theorem c488cb9dbded9c266 : Universal (edge c6b605b04c72dd83c) 16 :=
  combine_pieces c6b605b04c72dd83c c13a9bfce9348d075 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @c4e85ab5dd7dac3a7) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ccdd33df0cebfe36d : Universal (edge c9ca27b31f24b380a) 18 :=
  by_window ([c94d7c7ee4e020862] : List (Rule (edge c9ca27b31f24b380a))).get 18 0 9 (by decide) (by decide)

theorem ca7ee83f672fef942 : Universal (edge c6ab0918bcdc96009) 20 :=
  by_window ([c632e5e6331efba1a] : List (Rule (edge c6ab0918bcdc96009))).get 20 0 10 (by decide) (by decide)

noncomputable def c06a60c30d96743dd : PortOrder.Rule (edge c4c42c95bd336b39e) :=
  PortOrder.labelled c4c42c95bd336b39e (PortOrder.four 0 10 8 0) (PortOrder.four 0 13 8 0) (PortOrder.four 0 13 18 0)
    (PortOrder.forests c506505ea77394bb5 c1d0ebae3420172ff c0ac2352b3caf5ecb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c1d0ebae3420172ff c0ac2352b3caf5ecb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c8e92e409e387f7eb) (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235))
    c44164e14c2a3280b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4c42c95bd336b39e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c1d0ebae3420172ff c0ac2352b3caf5ecb c506505ea77394bb5) p)) (c44164e14c2a3280b e.1) (c44164e14c2a3280b e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c9199649279c4482c : Rule (edge c4bcf9a234612eba6) :=
  labelled_rule c4bcf9a234612eba6 c506505ea77394bb5 c5e1922fe6e3b0baa ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c21064e39314a1019) (by decide) (by decide)

def cf72ffe3525ce2bf2 : Rule (edge c4bcf9a234612eba6) :=
  labelled_rule c4bcf9a234612eba6 c357dc492df115dba c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c16f3baa966ce97d5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c37ef4dce3c572600 : Universal (edge cb6cd6e6438bd34d6) 11 :=
  combine_pieces cb6cd6e6438bd34d6 ca5855d8084026f7a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c306654c8226ff441) (by exact @c23283b870e88006f) (by decide) (by decide)

def c2d686c0e30581000 : Rule (edge c287ff8e3213c7e59) :=
  labelled_rule c287ff8e3213c7e59 cde4c871048ec9bac c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @ca8f0ebe044a501ee) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca9c63466669f3ead : Universal (edge c1750214bce3a5651) 13 :=
  LeafCertificates.relabel c1750214bce3a5651 c1d0ebae3420172ff ([0, 1, 2, 3, 4, 6, 5, 7, 8, 9]).get false (by decide) (by decide) (by exact @c8e92e409e387f7eb) (by decide)

def c4f1cc28210bc43ab : Rule (edge c228c78de7af7aa03) :=
  labelled_rule c228c78de7af7aa03 c689d567b4dc9f646 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c59218c862281ec8a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc72e45f407e21cd7 : Universal (edge c12ed55a4e064aeec) 13 :=
  combine_pieces c12ed55a4e064aeec c3a569cde57179448 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @cf6da3651603489f0) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c93438afdc7766f08 : Universal (edge cd2417d3b9acf285f) 13 :=
  combine_pieces cd2417d3b9acf285f cd2a3887364d45a03 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @c39ca3cee2c7c6717) (by exact @c23283b870e88006f) (by decide) (by decide)

def c55a9454d65e45c2f : Rule (edge c39f70b4a387715e8) :=
  labelled_rule c39f70b4a387715e8 cbcf4de6586a4c3b2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c28cd861b947936f6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf760047a71ee939b : Universal (edge c1174e6d06029eaed) 15 :=
  combine_pieces c1174e6d06029eaed cd2a3887364d45a03 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @c39ca3cee2c7c6717) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c159ea83ad366befd : Universal (edge c354c4f2ed14040e5) 15 :=
  by_window ([ca88fae91a827f0b9, c982c6fc2c8d8953f] : List (Rule (edge c354c4f2ed14040e5))).get 15 1 5 (by decide) (by decide)

def caed5170c96bb286b : Rule (edge c94eff8b939f52fac) :=
  labelled_rule c94eff8b939f52fac c73676013fcb98ace c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c4d3b60abd46266c6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3c79236cd45b85f2 : Universal (edge c96b3634a8c2c1ffb) 16 :=
  combine_pieces c96b3634a8c2c1ffb cbb97f09d6edaece1 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @c0e533f827f976de9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c2c7927454ea4500e : Universal (edge c291de2b366c216b5) 16 :=
  LeafCertificates.relabel c291de2b366c216b5 c5f2da4e15b509d7d ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c826d99fbd1d1a0e7) (by decide)

def cb20fa196550a243e : Rule (edge cc86aa639de38c3e5) :=
  labelled_rule cc86aa639de38c3e5 c4781a4657d72e7b6 c6a572021e30cbbe7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c60fb9e5b4e64f009) (by decide) (by decide)

def c1792ecdfcf000415 : Rule (edge c18463b402d3ecefa) :=
  labelled_rule c18463b402d3ecefa cd94816d2f830146a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c665ea2569d76a34f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c95d643e53e8b6bce : Rule (edge c18463b402d3ecefa) :=
  labelled_rule c18463b402d3ecefa c810366508c4f665f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7]).get
    11 3 (by exact @cde951086e9e18577) (by exact @c23283b870e88006f) (by decide) (by decide)

def cd5456bd12bd846b9 : Rule (edge c7588e3b9a4163ac5) :=
  labelled_rule c7588e3b9a4163ac5 c4781a4657d72e7b6 c9bb1128c54dfa19a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @ccfddcbdbe64f901d) (by decide) (by decide)

theorem c4c76b14253ba6f2f : Universal (edge ce0e4e39dbae26b27) 12 :=
  combine_pieces ce0e4e39dbae26b27 c337972b8296fe208 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @c4ce5c82afafcec73) (by exact @c23283b870e88006f) (by decide) (by decide)

noncomputable def c1ce9c59117a557d0 : PortOrder.Rule (edge c7588e3b9a4163ac5) :=
  PortOrder.labelled c7588e3b9a4163ac5 (PortOrder.four 1 10 1 3) (PortOrder.four 1 13 1 3) (PortOrder.four 14 13 15 13)
    (PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c4781a4657d72e7b6 c333a878e83ea8d96) (PortOrder.four_bounds c4781a4657d72e7b6 c1d0ebae3420172ff c4781a4657d72e7b6 c333a878e83ea8d96 (by exact @cd06fbaed28e3fe49) (by exact @c8e92e409e387f7eb) (by exact @cd06fbaed28e3fe49) (by exact @c23283b870e88006f))
    cea3db20eaf6dffbf (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7588e3b9a4163ac5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c4781a4657d72e7b6 c333a878e83ea8d96) p)) (cea3db20eaf6dffbf e.1) (cea3db20eaf6dffbf e.2)))=true by decide) e he))
    [(false,true), (true,true), (false,false), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc625a78a715d174a : PortOrder.Rule (edge c7588e3b9a4163ac5) :=
  PortOrder.labelled c7588e3b9a4163ac5 (PortOrder.four 1 10 1 3) (PortOrder.four 1 13 1 3) (PortOrder.four 1 14 12 15)
    (PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c4781a4657d72e7b6 c333a878e83ea8d96) (PortOrder.four_bounds c4781a4657d72e7b6 c1d0ebae3420172ff c4781a4657d72e7b6 c333a878e83ea8d96 (by exact @cd06fbaed28e3fe49) (by exact @c8e92e409e387f7eb) (by exact @cd06fbaed28e3fe49) (by exact @c23283b870e88006f))
    cea3db20eaf6dffbf (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7588e3b9a4163ac5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c4781a4657d72e7b6 c333a878e83ea8d96) p)) (cea3db20eaf6dffbf e.1) (cea3db20eaf6dffbf e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c45eeab509001c32e : Rule (edge cc9118d5de831fa60) :=
  labelled_rule cc9118d5de831fa60 c4781a4657d72e7b6 cd0ef46f26704eb32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @cb30ac84d3b8f23b8) (by decide) (by decide)

theorem cbc2964931ee71c63 : Universal (edge c5690ff22cfa9dbb1) 13 :=
  combine_pieces c5690ff22cfa9dbb1 ce8e7674fbea84ef7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @c5f80bd3699184636) (by exact @c23283b870e88006f) (by decide) (by decide)

def c0ae0f4609a8609b1 : Rule (edge cdfb1e66d78be6697) :=
  labelled_rule cdfb1e66d78be6697 c0d32075a013b2a50 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c472185c637cfb06f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7ec9aa882c97be9c : Rule (edge cdfb1e66d78be6697) :=
  labelled_rule cdfb1e66d78be6697 c810366508c4f665f c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inr (.inl 3)]).get
    11 4 (by exact @cde951086e9e18577) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c336a03e8f04d6848 : Universal (edge c349687479f96334b) 14 :=
  combine_pieces c349687479f96334b c628506a83976f350 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @ca18be81d390bfdcf) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c6f881a6083e5c253 : Universal (edge c9c4aad52b52a4ac3) 15 :=
  combine_pieces c9c4aad52b52a4ac3 ce8e7674fbea84ef7 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @c5f80bd3699184636) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c8fb47e516a0d48ad : Universal (edge cb036e162b2442595) 20 :=
  combine_pieces cb036e162b2442595 ca75e1665b73ff26a c1d0ebae3420172ff ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @c57f955a9a1a3c529) (by exact @c8e92e409e387f7eb) (by decide) (by decide)

def cb5da01496c53d4c1 : Rule (edge c8352684c304e1816) :=
  labelled_rule c8352684c304e1816 c49cc43d9e41d3177 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c60783be67e22518a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2dd1217a3782534a : Rule (edge c8352684c304e1816) :=
  labelled_rule c8352684c304e1816 c810366508c4f665f c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @cde951086e9e18577) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem ce11813c2e0c28167 : Universal (edge c5321911615d10de5) 16 :=
  combine_pieces c5321911615d10de5 c4bdb2e1dd1a33394 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @caef29b54ac70f498) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c0cbbd5dc24239590 : Universal (edge ce3193459411e03f1) 16 :=
  combine_pieces ce3193459411e03f1 cd5d6bc4de99ddce7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @ce41bbb67b83e03e3) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c30a36d893841cefd : Universal (edge cf5bd3783d500b29f) 21 :=
  combine_pieces cf5bd3783d500b29f c3adb420ef0525533 c1d0ebae3420172ff ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c600e828d8f7722b9) (by exact @c8e92e409e387f7eb) (by decide) (by decide)

theorem c0dfd688298517a27 : Universal (edge c824eaafa507dcc57) 16 :=
  LeafCertificates.relabel c824eaafa507dcc57 cfe84d1ea04da0720 ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c137a8c0415131e25) (by decide)

def c052dbdcc255efff9 : Rule (edge ccf8bac45710f7ac1) :=
  labelled_rule ccf8bac45710f7ac1 c810366508c4f665f c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    11 6 (by exact @cde951086e9e18577) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def ccdb84f6ec1b9048a : Rule (edge c736ce08a7084cacc) :=
  labelled_rule c736ce08a7084cacc c4781a4657d72e7b6 cbaf343c3412690fe ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @caef70114cdf5bbba) (by decide) (by decide)

theorem cfb93148047cb7b43 : Universal (edge c62d185f69661d711) 13 :=
  combine_pieces c62d185f69661d711 c1d0ec7644b4cdd4c c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @cdb443b5e08733cd8) (by exact @c23283b870e88006f) (by decide) (by decide)

def c5272c5eef2670897 : Rule (edge c21ad9d069112392c) :=
  labelled_rule c21ad9d069112392c c442f5e8b0f595cb5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c94daa0e57053caa3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb733f8b801acbe17 : Universal (edge c3105e97db1d4bdae) 15 :=
  combine_pieces c3105e97db1d4bdae c1d0ec7644b4cdd4c c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @cdb443b5e08733cd8) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem ce373f5e4755f5202 : Universal (edge c8521adf6f89f9f11) 15 :=
  combine_pieces c8521adf6f89f9f11 c845da41252aa8c32 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 3 (by exact @caec7cee6d15d332d) (by exact @c23283b870e88006f) (by decide) (by decide)

noncomputable def ccf01a713a960299a : PortOrder.Rule (edge cf1870bf8b4f025e5) :=
  PortOrder.labelled cf1870bf8b4f025e5 (PortOrder.four 1 10 2 3) (PortOrder.four 1 13 2 3) (PortOrder.four 14 13 16 13)
    (PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c333a878e83ea8d96) (PortOrder.four_bounds c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c333a878e83ea8d96 (by exact @cd06fbaed28e3fe49) (by exact @c8e92e409e387f7eb) (by exact @cdc2b1b079392c4a9) (by exact @c23283b870e88006f))
    c6707a590166f23b1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1870bf8b4f025e5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c333a878e83ea8d96) p)) (c6707a590166f23b1 e.1) (c6707a590166f23b1 e.2)))=true by decide) e he))
    [(false,true), (true,true), (false,false), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca6522b4ef40a8efa : PortOrder.Rule (edge cf1870bf8b4f025e5) :=
  PortOrder.labelled cf1870bf8b4f025e5 (PortOrder.four 1 10 2 3) (PortOrder.four 1 13 2 3) (PortOrder.four 1 14 13 16)
    (PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c333a878e83ea8d96) (PortOrder.four_bounds c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c333a878e83ea8d96 (by exact @cd06fbaed28e3fe49) (by exact @c8e92e409e387f7eb) (by exact @cdc2b1b079392c4a9) (by exact @c23283b870e88006f))
    c6707a590166f23b1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1870bf8b4f025e5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c333a878e83ea8d96) p)) (c6707a590166f23b1 e.1) (c6707a590166f23b1 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c0b4af6aa5f3e77dc : Rule (edge ca6249a731e2d5ded) :=
  labelled_rule ca6249a731e2d5ded c2106655c758c3425 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c79b4e82ab450b54d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc9f6a2d33bd3abb2 : Universal (edge cb0f24c45b51d27c9) 16 :=
  by_window ([c01de659d7c20894c, c321b4f11fdc16040] : List (Rule (edge cb0f24c45b51d27c9))).get 16 1 4 (by decide) (by decide)

theorem c8f18560b65daa340 : Universal (edge c66c96db1527363ac) 17 :=
  combine_pieces c66c96db1527363ac c7597bc2a2f701aa0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @cb74688b5d58abe8f) (by exact @c23283b870e88006f) (by decide) (by decide)

noncomputable def c6a87780998dc18a1 : PortOrder.Rule (edge cbc926da01feba0e9) :=
  PortOrder.labelled cbc926da01feba0e9 (PortOrder.four 1 10 2 4) (PortOrder.four 1 13 2 4) (PortOrder.four 1 14 17 15)
    (PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c4038fb9b25c265fd) (PortOrder.four_bounds c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c4038fb9b25c265fd (by exact @cd06fbaed28e3fe49) (by exact @c8e92e409e387f7eb) (by exact @cdc2b1b079392c4a9) (by exact @cc08c759421f57f75))
    cd5183096f47c2b7d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbc926da01feba0e9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c4038fb9b25c265fd) p)) (cd5183096f47c2b7d e.1) (cd5183096f47c2b7d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c287642161243ff7c : PortOrder.Rule (edge cbc926da01feba0e9) :=
  PortOrder.labelled cbc926da01feba0e9 (PortOrder.four 1 10 2 4) (PortOrder.four 1 13 2 4) (PortOrder.four 1 14 13 17)
    (PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c4038fb9b25c265fd) (PortOrder.four_bounds c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c4038fb9b25c265fd (by exact @cd06fbaed28e3fe49) (by exact @c8e92e409e387f7eb) (by exact @cdc2b1b079392c4a9) (by exact @cc08c759421f57f75))
    cd5183096f47c2b7d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbc926da01feba0e9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4781a4657d72e7b6 c1d0ebae3420172ff c318e866e782d32cc c4038fb9b25c265fd) p)) (cd5183096f47c2b7d e.1) (cd5183096f47c2b7d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2ad1dabfdb9fb1e4 : PortOrder.Rule (edge c18330694a563c25a) :=
  PortOrder.labelled c18330694a563c25a (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c18330694a563c25a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7d843353d7dc4342 : PortOrder.Rule (edge cc5426f82b5e0aa78) :=
  PortOrder.labelled cc5426f82b5e0aa78 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc5426f82b5e0aa78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb4810dde12f8cfe : PortOrder.Rule (edge c289598879e416936) :=
  PortOrder.labelled c289598879e416936 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c289598879e416936.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c51e5fd9103b49fc0 : PortOrder.Rule (edge c928d73c3ef2393da) :=
  PortOrder.labelled c928d73c3ef2393da (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c928d73c3ef2393da.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9636ee91231dcdf0 : PortOrder.Rule (edge c614b8e2bc1baa4b9) :=
  PortOrder.labelled c614b8e2bc1baa4b9 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c614b8e2bc1baa4b9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7977de3b854b9d01 : PortOrder.Rule (edge ce57e7a6afc5e62fd) :=
  PortOrder.labelled ce57e7a6afc5e62fd (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce57e7a6afc5e62fd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca5a1cc135e399b51 : PortOrder.Rule (edge ca181f628b0b1b1a6) :=
  PortOrder.labelled ca181f628b0b1b1a6 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca181f628b0b1b1a6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c1e6b1cc533f72a4e c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6dea45291e5198b1 : PortOrder.Rule (edge c48b9a0927fc0e8dc) :=
  PortOrder.labelled c48b9a0927fc0e8dc (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c48b9a0927fc0e8dc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cff855b33830feb50 : Universal (edge cb5208d9aa9f460e2) 19 :=
  LeafCertificates.relabel cb5208d9aa9f460e2 c2fdafbb5e313fc9a ([6, 5, 7, 8, 10, 9, 11, 12, 0, 13, 14, 1, 2, 3, 4, 15, 16, 17]).get false (by decide) (by decide) (by exact @cada3e6b53e8087f5) (by decide)

def c66520972a039d317 : Rule (edge cf017c977bedeb8ea) :=
  labelled_rule cf017c977bedeb8ea c000598350822ff74 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @cb3d5ce2f414d2ce4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cda674f4f4eb5dc17 : Rule (edge c6b93df5ababede08) :=
  labelled_rule c6b93df5ababede08 c531d5da782b8bd36 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @ccc5f1547896a7b32) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ca719e225f57835de : PortOrder.Rule (edge c21ed2a7cd8e1181e) :=
  PortOrder.labelled c21ed2a7cd8e1181e (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cc0fcbc5d33ab762c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cc0fcbc5d33ab762c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c86f35c7c2e058e75) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c21ed2a7cd8e1181e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cc0fcbc5d33ab762c c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9d1622caf763833c : PortOrder.Rule (edge c21ed2a7cd8e1181e) :=
  PortOrder.labelled c21ed2a7cd8e1181e (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c21ed2a7cd8e1181e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce3e606c0f2232666 : PortOrder.Rule (edge c21ed2a7cd8e1181e) :=
  PortOrder.labelled c21ed2a7cd8e1181e (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c21ed2a7cd8e1181e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c332981545ebd4e8b : PortOrder.Rule (edge c90fb8f5aa228e814) :=
  PortOrder.labelled c90fb8f5aa228e814 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce1e0c85e50d076c6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ce1e0c85e50d076c6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cb1d235dbe75e9bf6) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c90fb8f5aa228e814.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce1e0c85e50d076c6 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13d1c14496c049f2 : PortOrder.Rule (edge c90fb8f5aa228e814) :=
  PortOrder.labelled c90fb8f5aa228e814 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c90fb8f5aa228e814.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca93112e728e9c4e7 : PortOrder.Rule (edge c90fb8f5aa228e814) :=
  PortOrder.labelled c90fb8f5aa228e814 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c90fb8f5aa228e814.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cacb892b10ee20028 : PortOrder.Rule (edge cbaa605461733b3ac) :=
  PortOrder.labelled cbaa605461733b3ac (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5f315c32584dcf70 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5f315c32584dcf70 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c30b24391cc6303b8) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbaa605461733b3ac.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5f315c32584dcf70 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd77516083c2acfdb : PortOrder.Rule (edge cbaa605461733b3ac) :=
  PortOrder.labelled cbaa605461733b3ac (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbaa605461733b3ac.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3a6b79d49aacef4d : PortOrder.Rule (edge cbaa605461733b3ac) :=
  PortOrder.labelled cbaa605461733b3ac (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbaa605461733b3ac.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb535bcd933b76258 : PortOrder.Rule (edge cc8fd248387a0562b) :=
  PortOrder.labelled cc8fd248387a0562b (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5744d4e4301a2b5b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5744d4e4301a2b5b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cf629c1c95e9de9df) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc8fd248387a0562b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5744d4e4301a2b5b c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8df30becb10435bc : PortOrder.Rule (edge cc8fd248387a0562b) :=
  PortOrder.labelled cc8fd248387a0562b (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc8fd248387a0562b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c78481027fbf309aa : PortOrder.Rule (edge cc8fd248387a0562b) :=
  PortOrder.labelled cc8fd248387a0562b (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc8fd248387a0562b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c6d89091bc536027e : Universal (edge ca5707fafa22e5df1) 17 :=
  combine_pieces ca5707fafa22e5df1 c950e2680d78b690a cdaba38eb5d5c1354 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c36c912e33654c194) (by exact @c36b0a0bd9ff19c9c) (by decide) (by decide)

noncomputable def cd0d1a9ed432286b1 : PortOrder.Rule (edge c7f5bf6fa52743785) :=
  PortOrder.labelled c7f5bf6fa52743785 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f5bf6fa52743785.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c36fa52f3d9a912c9 : PortOrder.Rule (edge c7f5bf6fa52743785) :=
  PortOrder.labelled c7f5bf6fa52743785 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f5bf6fa52743785.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7f55b58c81053017 : PortOrder.Rule (edge c16bbedc202a3c9ab) :=
  PortOrder.labelled c16bbedc202a3c9ab (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16bbedc202a3c9ab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8a5fe8a0ccae7ee3 : PortOrder.Rule (edge c16bbedc202a3c9ab) :=
  PortOrder.labelled c16bbedc202a3c9ab (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16bbedc202a3c9ab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c77505055092e5f92 : PortOrder.Rule (edge c8df221a30ab03288) :=
  PortOrder.labelled c8df221a30ab03288 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cfc5b2974a38ef357 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cfc5b2974a38ef357 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c70d00c22acccba76) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8df221a30ab03288.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cfc5b2974a38ef357 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c002b14901eb48bf7 : PortOrder.Rule (edge c8df221a30ab03288) :=
  PortOrder.labelled c8df221a30ab03288 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8df221a30ab03288.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c26eaa2290761c709 : PortOrder.Rule (edge c8df221a30ab03288) :=
  PortOrder.labelled c8df221a30ab03288 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8df221a30ab03288.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbd82559fa8e8378b : PortOrder.Rule (edge ccc9b8d5a062b0bb7) :=
  PortOrder.labelled ccc9b8d5a062b0bb7 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccc9b8d5a062b0bb7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cac2bb2c8afaabafe : PortOrder.Rule (edge ccc9b8d5a062b0bb7) :=
  PortOrder.labelled ccc9b8d5a062b0bb7 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccc9b8d5a062b0bb7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c611253001e04bac6 : PortOrder.Rule (edge c2dbd38bb6a5f0dc9) :=
  PortOrder.labelled c2dbd38bb6a5f0dc9 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb421744788572e9b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cb421744788572e9b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cea3aa77f0ec8e4fe) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2dbd38bb6a5f0dc9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb421744788572e9b c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd3136ff89677bcfa : PortOrder.Rule (edge c2dbd38bb6a5f0dc9) :=
  PortOrder.labelled c2dbd38bb6a5f0dc9 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2dbd38bb6a5f0dc9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5830dc08fcd931d9 : PortOrder.Rule (edge c2dbd38bb6a5f0dc9) :=
  PortOrder.labelled c2dbd38bb6a5f0dc9 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c95558773db18d0d2) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2dbd38bb6a5f0dc9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c1e6b1cc533f72a4e c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3171c674111a4d87 : PortOrder.Rule (edge c1c32158764ea5f5e) :=
  PortOrder.labelled c1c32158764ea5f5e (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1c32158764ea5f5e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c547177bf992aae35 : PortOrder.Rule (edge c51717bb36ddf05e1) :=
  PortOrder.labelled c51717bb36ddf05e1 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c51717bb36ddf05e1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c31de6bd58de675e8 : PortOrder.Rule (edge c1546dd49f6bc555c) :=
  PortOrder.labelled c1546dd49f6bc555c (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1546dd49f6bc555c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cbb77788e85c0e478 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfe41e99951e3b901 : PortOrder.Rule (edge c1b516ace5ff1a98a) :=
  PortOrder.labelled c1b516ace5ff1a98a (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1b516ace5ff1a98a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cbb77788e85c0e478 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c77a01dd29512b615 : PortOrder.Rule (edge cd80e3e90cb16438d) :=
  PortOrder.labelled cd80e3e90cb16438d (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd80e3e90cb16438d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cbb77788e85c0e478 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c48f702c27a09d006 : PortOrder.Rule (edge c87b668504544bb15) :=
  PortOrder.labelled c87b668504544bb15 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c87b668504544bb15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cbb77788e85c0e478 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3f2a60427da1795c : PortOrder.Rule (edge c2bfbaa81099bbba7) :=
  PortOrder.labelled c2bfbaa81099bbba7 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2bfbaa81099bbba7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cbb77788e85c0e478 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c209ff7b4e402276c : PortOrder.Rule (edge ce7a70915d66158d2) :=
  PortOrder.labelled ce7a70915d66158d2 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e cbb77788e85c0e478 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce7a70915d66158d2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cbb77788e85c0e478 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c8955f9a4c6ba457c : Rule (edge c52df0cc243f9c8e9) :=
  labelled_rule c52df0cc243f9c8e9 c861802e444a54b9c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @c988e95a52e7aa4f4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ceaa84fcdfe09ac46 : Universal (edge c4285982d2bbb6463) 14 :=
  combine_pieces c4285982d2bbb6463 c3dfe50edbf9c4a89 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @ccafd2d9d865900d9) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c249b7e12f89694a0 : Rule (edge c0e8ea13dc16b9119) :=
  labelled_rule c0e8ea13dc16b9119 c23c160a343dda29e c70e251a014d3980c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c42b937ce2f4e68c8) (by decide) (by decide)

def c674bfabe7c15cb94 : Rule (edge cf62390cb1ae247fb) :=
  labelled_rule cf62390cb1ae247fb cbb6c12bdc0bfb653 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c407c881945c00713) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5cde6f92a853507c : Universal (edge c3b58bcee1c1d2846) 16 :=
  combine_pieces c3b58bcee1c1d2846 c9cc955fbd41ceaf5 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @ce1670aebeca749ba) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c9ca2eeb0cdfc85c0 : Rule (edge cf62390cb1ae247fb) :=
  labelled_rule cf62390cb1ae247fb c610b7f39ce6e06a1 ce32bf66885d3c521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 14 (by exact @c3ce7e2d578d5b7e1) (by exact @c4b10785a9513714d) (by decide) (by decide)

def c0c6065517afe74e1 : Rule (edge c34a2f0290f9c014c) :=
  labelled_rule c34a2f0290f9c014c c610b7f39ce6e06a1 c70e251a014d3980c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c42b937ce2f4e68c8) (by decide) (by decide)

def c36aeebc2c5fce6d8 : Rule (edge cd87bd5ec55487cf9) :=
  labelled_rule cd87bd5ec55487cf9 ccaba312b79c3903b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @c58de68ca82ffe410) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c50103969fa075a57 : Rule (edge c1ff27f506987da73) :=
  labelled_rule c1ff27f506987da73 c8fc51f7eb37c7936 ce32bf66885d3c521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 14 (by exact @c9a42a21c55c730d0) (by exact @c4b10785a9513714d) (by decide) (by decide)

def c689f602149158c20 : Rule (edge c0dd67cbdbc1c0728) :=
  labelled_rule c0dd67cbdbc1c0728 c8fc51f7eb37c7936 c70e251a014d3980c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c42b937ce2f4e68c8) (by decide) (by decide)

noncomputable def cefa4e9b20c5bcde9 : PortOrder.Rule (edge c545d3645d0017032) :=
  PortOrder.labelled c545d3645d0017032 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cdfa9e3fe1d6cddcf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cdfa9e3fe1d6cddcf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca9bdf9599ed1aa14) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c545d3645d0017032.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cdfa9e3fe1d6cddcf c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c35fceef3088b3b75 : PortOrder.Rule (edge c545d3645d0017032) :=
  PortOrder.labelled c545d3645d0017032 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c545d3645d0017032.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbf18e859e54dd8b5 : PortOrder.Rule (edge c545d3645d0017032) :=
  PortOrder.labelled c545d3645d0017032 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c545d3645d0017032.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdbc1e2b22f549bde : PortOrder.Rule (edge cf63ee0c72fe5ac73) :=
  PortOrder.labelled cf63ee0c72fe5ac73 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cdf1f0fadfcb33dec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cdf1f0fadfcb33dec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c8ffe0f70a1bd66ae) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf63ee0c72fe5ac73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cdf1f0fadfcb33dec c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c56b07c146ed4bb64 : PortOrder.Rule (edge cf63ee0c72fe5ac73) :=
  PortOrder.labelled cf63ee0c72fe5ac73 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf63ee0c72fe5ac73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8c4951373a5b3a00 : PortOrder.Rule (edge cf63ee0c72fe5ac73) :=
  PortOrder.labelled cf63ee0c72fe5ac73 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf63ee0c72fe5ac73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdb6fdfef712e9788 : PortOrder.Rule (edge ca985c5da41f0b5e8) :=
  PortOrder.labelled ca985c5da41f0b5e8 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c17df21cf71e37b7e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c17df21cf71e37b7e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ce6807c5187002a29) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca985c5da41f0b5e8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c17df21cf71e37b7e c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced0e7b0f75ee055d : PortOrder.Rule (edge ca985c5da41f0b5e8) :=
  PortOrder.labelled ca985c5da41f0b5e8 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca985c5da41f0b5e8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cecd23acd962461c8 : PortOrder.Rule (edge ca985c5da41f0b5e8) :=
  PortOrder.labelled ca985c5da41f0b5e8 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca985c5da41f0b5e8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce2c1b60e366e9c11 : PortOrder.Rule (edge cae56f959db318eae) :=
  PortOrder.labelled cae56f959db318eae (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7f3517d3cd794def c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c7f3517d3cd794def c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6cc472bda0294767) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cae56f959db318eae.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7f3517d3cd794def c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4e9e3b61645173b5 : PortOrder.Rule (edge cae56f959db318eae) :=
  PortOrder.labelled cae56f959db318eae (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cae56f959db318eae.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c260af80f9c7ec426 : PortOrder.Rule (edge cae56f959db318eae) :=
  PortOrder.labelled cae56f959db318eae (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cae56f959db318eae.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2a7c4a515889eeae : PortOrder.Rule (edge c4cde94291d709e18) :=
  PortOrder.labelled c4cde94291d709e18 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4cde94291d709e18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc62a9671b572baa9 : PortOrder.Rule (edge c4cde94291d709e18) :=
  PortOrder.labelled c4cde94291d709e18 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4cde94291d709e18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cbb77788e85c0e478 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8cc3fda238a36ccd : PortOrder.Rule (edge c13922181decc16e0) :=
  PortOrder.labelled c13922181decc16e0 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cfa3cb71e63173a88 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cfa3cb71e63173a88 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c762c01aaabc39b00) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c13922181decc16e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cfa3cb71e63173a88 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cab7d2f3cab4b9f08 : PortOrder.Rule (edge c13922181decc16e0) :=
  PortOrder.labelled c13922181decc16e0 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c13922181decc16e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c832bcb72e3523541 : PortOrder.Rule (edge c13922181decc16e0) :=
  PortOrder.labelled c13922181decc16e0 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c13922181decc16e0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c57999b83f55b1e62 : PortOrder.Rule (edge cd2fef2c2250c2c89) :=
  PortOrder.labelled cd2fef2c2250c2c89 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cda6655a835a62956 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cda6655a835a62956 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c78c78e92a2f84763) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd2fef2c2250c2c89.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cda6655a835a62956 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c48f7036bc6608fd5 : PortOrder.Rule (edge cd2fef2c2250c2c89) :=
  PortOrder.labelled cd2fef2c2250c2c89 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd2fef2c2250c2c89.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbc1d52435a7877d5 : PortOrder.Rule (edge cd2fef2c2250c2c89) :=
  PortOrder.labelled cd2fef2c2250c2c89 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd2fef2c2250c2c89.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c643cd12e0aca6589 : PortOrder.Rule (edge cf27b496d20a727d7) :=
  PortOrder.labelled cf27b496d20a727d7 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c255af75f3bdf2eea c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c255af75f3bdf2eea c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c09adea141dd7f58d) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf27b496d20a727d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c255af75f3bdf2eea c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf44fcbb9d60b1ea2 : PortOrder.Rule (edge cf27b496d20a727d7) :=
  PortOrder.labelled cf27b496d20a727d7 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf27b496d20a727d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca40135602d5f69b9 : PortOrder.Rule (edge cf27b496d20a727d7) :=
  PortOrder.labelled cf27b496d20a727d7 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf27b496d20a727d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc cbb77788e85c0e478 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca750ef90b7ae7205 : PortOrder.Rule (edge ca040f0a212d1217f) :=
  PortOrder.labelled ca040f0a212d1217f (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c62a981c63205387c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c62a981c63205387c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5e6b54aa74571dbc) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca040f0a212d1217f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c62a981c63205387c c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb88903acc8b66c4b : PortOrder.Rule (edge ca040f0a212d1217f) :=
  PortOrder.labelled ca040f0a212d1217f (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca040f0a212d1217f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc62211363b33073b : PortOrder.Rule (edge ca040f0a212d1217f) :=
  PortOrder.labelled ca040f0a212d1217f (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @cdd777232c6dc7857) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca040f0a212d1217f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cbb77788e85c0e478 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c79231e9aec47c213 : Rule (edge c32e0fee33a02f8ee) :=
  labelled_rule c32e0fee33a02f8ee c39bb80ec26b6b537 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c6f1952f700e19508) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6a885cf75dca99e6 : Rule (edge c97efc41742438203) :=
  labelled_rule c97efc41742438203 c1892f0eb9901b556 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c983f978dcf601387) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c70da19f03a1215be : PortOrder.Rule (edge c6918018517ca15de) :=
  PortOrder.labelled c6918018517ca15de (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6918018517ca15de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdc0fb7f9829177dc : PortOrder.Rule (edge cfadbe47b31d30154) :=
  PortOrder.labelled cfadbe47b31d30154 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfadbe47b31d30154.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf0ec0d85cb928e22 : PortOrder.Rule (edge cdfe9179b12f3b573) :=
  PortOrder.labelled cdfe9179b12f3b573 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdfe9179b12f3b573.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbcb66b36de8aed4b : PortOrder.Rule (edge c5392665fb056a6e7) :=
  PortOrder.labelled c5392665fb056a6e7 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5392665fb056a6e7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfe70b963ac1e14cc : PortOrder.Rule (edge c594e6105b46e84b9) :=
  PortOrder.labelled c594e6105b46e84b9 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c594e6105b46e84b9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6e7719a0d2a7358e : PortOrder.Rule (edge c228482bf61eaf1ce) :=
  PortOrder.labelled c228482bf61eaf1ce (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c228482bf61eaf1ce.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2226584526bb5537 : PortOrder.Rule (edge c1fecd786fb451a2c) :=
  PortOrder.labelled c1fecd786fb451a2c (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1fecd786fb451a2c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb2c2e80ccb5f4428 : PortOrder.Rule (edge cc3226f25b07597b6) :=
  PortOrder.labelled cc3226f25b07597b6 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc3226f25b07597b6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c5d9c70f270927f4f : Universal (edge c862c80419a7200aa) 16 :=
  combine_pieces c862c80419a7200aa ca7041f2c8a3cbc40 c85f9d5e004d18110 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    6 12 (by exact @c7ef576e8d13563da) (by exact @cd35401d1b9415825) (by decide) (by decide)

theorem c5c8d87e1077131ab : Universal (edge c6e1d40dd8538b2d3) 10 :=
  LeafCertificates.relabel c6e1d40dd8538b2d3 c9f7e7f9e735e3969 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @c8e1b072379b01a93) (by decide)

theorem c49ac340a88d5b2c5 : Universal (edge c6b8612d6bbbb2348) 14 :=
  combine_pieces c6b8612d6bbbb2348 ce2656a20148c8082 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @cc9254940b3c57bc7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cfc49e0c1c9e128ba : Universal (edge c3f581db832506b50) 17 :=
  combine_pieces c3f581db832506b50 c7f26bb9220e70106 cab6ece87d3fa4ad7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c719cff2efa3da211) (by decide) (by decide)

theorem c4cb24bce4e40e157 : Universal (edge c6b9e3bf468a9f360) 18 :=
  combine_pieces c6b9e3bf468a9f360 c7517c4eb6b9365ab cab6ece87d3fa4ad7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c719cff2efa3da211) (by decide) (by decide)

theorem c9fbb7d54904a8fc2 : Universal (edge c58f3a9c9ed6604a9) 16 :=
  combine_pieces c58f3a9c9ed6604a9 c67b5206dbb3d89c8 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @cecc96baecb207d85) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem ce4ce3e3141211a4b : Universal (edge c41d6648bd554aee2) 19 :=
  combine_pieces c41d6648bd554aee2 c69d8d0d152c89ee5 cab6ece87d3fa4ad7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @cc9f72d394a53c4be) (by exact @c719cff2efa3da211) (by decide) (by decide)

theorem c62e4c0ba0c3643c8 : Universal (edge c9729e4c057eae93a) 19 :=
  combine_pieces c9729e4c057eae93a c781525f525e11f87 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @c487c93e484ba17fc) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c7f2526549742ea18 : Rule (edge cef0a136dec4a69e5) :=
  labelled_rule cef0a136dec4a69e5 c610b7f39ce6e06a1 c47ae0e481ce0ee65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c67ca813caba3f1ed) (by decide) (by decide)

theorem cca6e3bd091439536 : Universal (edge cc5db0d8611b870fe) 20 :=
  combine_pieces cc5db0d8611b870fe c014a5221047c15a2 cab6ece87d3fa4ad7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @cc8b27ec988f3f5f0) (by exact @c719cff2efa3da211) (by decide) (by decide)

def c46534e4a761477a1 : Rule (edge c2a294b09280f5d0a) :=
  labelled_rule c2a294b09280f5d0a c3a927a66878171af c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @cc7eadce3f266c159) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0e397bb3c4a2fcd1 : Rule (edge c50f64decd16b9c48) :=
  labelled_rule c50f64decd16b9c48 c8fc51f7eb37c7936 c47ae0e481ce0ee65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c67ca813caba3f1ed) (by decide) (by decide)

noncomputable def c4f0f9f0ef1e50bf6 : PortOrder.Rule (edge ccd8bebc3d89058ac) :=
  PortOrder.labelled ccd8bebc3d89058ac (PortOrder.four 0 2 17 0) (PortOrder.four 0 2 19 0) (PortOrder.four 0 19 19 0)
    (PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c52fee4e726a590b2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cf6e31052a120d75e c52fee4e726a590b2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7a9b827b73cf5980) (by exact @cacffcf1c4c19adf4) (by exact @c7227043c9b76d235))
    cb7e2f88170aba37a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccd8bebc3d89058ac.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c52fee4e726a590b2 c506505ea77394bb5) p)) (cb7e2f88170aba37a e.1) (cb7e2f88170aba37a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2359da2164b044b1 : PortOrder.Rule (edge c92348b0efedf5c87) :=
  PortOrder.labelled c92348b0efedf5c87 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c68b88b362e73e075 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c68b88b362e73e075 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cf0f7e451842e39e5) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c92348b0efedf5c87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c68b88b362e73e075 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c021e9176be13169e : PortOrder.Rule (edge c92348b0efedf5c87) :=
  PortOrder.labelled c92348b0efedf5c87 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c92348b0efedf5c87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce7aeecec44d1d63d : PortOrder.Rule (edge c92348b0efedf5c87) :=
  PortOrder.labelled c92348b0efedf5c87 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c92348b0efedf5c87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c52bc504ee68b8b9f : PortOrder.Rule (edge c4b4abd29194c3174) :=
  PortOrder.labelled c4b4abd29194c3174 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c25d17d3b95fead47 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c25d17d3b95fead47 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c2dff957ca4e5cc52) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b4abd29194c3174.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c25d17d3b95fead47 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7e712d3e355a7e55 : PortOrder.Rule (edge c4b4abd29194c3174) :=
  PortOrder.labelled c4b4abd29194c3174 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b4abd29194c3174.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3af89ece1e9e053e : PortOrder.Rule (edge c4b4abd29194c3174) :=
  PortOrder.labelled c4b4abd29194c3174 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b4abd29194c3174.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c248da1084ba21e1a : PortOrder.Rule (edge cccfc17407724e8b6) :=
  PortOrder.labelled cccfc17407724e8b6 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7c8092fc65fd56bd c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c7c8092fc65fd56bd c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6ad33773486868fe) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cccfc17407724e8b6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7c8092fc65fd56bd c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c75f1f08459b2343f : PortOrder.Rule (edge cccfc17407724e8b6) :=
  PortOrder.labelled cccfc17407724e8b6 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cccfc17407724e8b6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc960d53151e3b138 : PortOrder.Rule (edge cccfc17407724e8b6) :=
  PortOrder.labelled cccfc17407724e8b6 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cccfc17407724e8b6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd3b107171df82cf9 : PortOrder.Rule (edge c60fd1c32c4282dff) :=
  PortOrder.labelled c60fd1c32c4282dff (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c18f538208361c24e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c18f538208361c24e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cc149bd0a4625091f) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c60fd1c32c4282dff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c18f538208361c24e c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4ce5431f05a7c5e3 : PortOrder.Rule (edge c60fd1c32c4282dff) :=
  PortOrder.labelled c60fd1c32c4282dff (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c60fd1c32c4282dff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6695c7a476c3471d : PortOrder.Rule (edge c60fd1c32c4282dff) :=
  PortOrder.labelled c60fd1c32c4282dff (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c60fd1c32c4282dff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf0c18ace81cd150f : PortOrder.Rule (edge c24ef1c80f8352013) :=
  PortOrder.labelled c24ef1c80f8352013 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c24ef1c80f8352013.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccca5d925e0ad73d5 : PortOrder.Rule (edge c24ef1c80f8352013) :=
  PortOrder.labelled c24ef1c80f8352013 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c24ef1c80f8352013.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cffd6ee30ae024b5b : PortOrder.Rule (edge c1af476070071bc17) :=
  PortOrder.labelled c1af476070071bc17 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c67ae016b8362fdfa c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c67ae016b8362fdfa c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ccd713d0b498eb196) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1af476070071bc17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c67ae016b8362fdfa c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb4a165d4ddcad70 : PortOrder.Rule (edge c1af476070071bc17) :=
  PortOrder.labelled c1af476070071bc17 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1af476070071bc17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdedeac59a679aae1 : PortOrder.Rule (edge c1af476070071bc17) :=
  PortOrder.labelled c1af476070071bc17 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1af476070071bc17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7ae0980cc9aa47b0 : PortOrder.Rule (edge c535add9fe7e38059) :=
  PortOrder.labelled c535add9fe7e38059 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c63d383d851e78de5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c63d383d851e78de5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca82c3e77fb9eed13) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c535add9fe7e38059.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c63d383d851e78de5 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c915dab05e63fd1e9 : PortOrder.Rule (edge c535add9fe7e38059) :=
  PortOrder.labelled c535add9fe7e38059 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c535add9fe7e38059.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7695592fb5057ebd : PortOrder.Rule (edge c535add9fe7e38059) :=
  PortOrder.labelled c535add9fe7e38059 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c535add9fe7e38059.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc98d0a0b336a5df9 : PortOrder.Rule (edge c5a1d68262522fd0d) :=
  PortOrder.labelled c5a1d68262522fd0d (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c58a31bb3e2a236ad c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c58a31bb3e2a236ad c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6834b2248cfef463) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5a1d68262522fd0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c58a31bb3e2a236ad c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce561eb225f76a70c : PortOrder.Rule (edge c5a1d68262522fd0d) :=
  PortOrder.labelled c5a1d68262522fd0d (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5a1d68262522fd0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9af9dd79bd2399cf : PortOrder.Rule (edge c5a1d68262522fd0d) :=
  PortOrder.labelled c5a1d68262522fd0d (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5a1d68262522fd0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9bc9bca8c309b949 : PortOrder.Rule (edge c02b06194da1742e3) :=
  PortOrder.labelled c02b06194da1742e3 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5613b63824f1a455 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5613b63824f1a455 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c883ebbff2f93e498) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02b06194da1742e3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5613b63824f1a455 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce35ecbf8988da7a9 : PortOrder.Rule (edge c02b06194da1742e3) :=
  PortOrder.labelled c02b06194da1742e3 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02b06194da1742e3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c772532c13753a6aa : PortOrder.Rule (edge c02b06194da1742e3) :=
  PortOrder.labelled c02b06194da1742e3 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c719cff2efa3da211) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02b06194da1742e3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cab6ece87d3fa4ad7 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3a2bd80c20d40ca5 : Universal (edge c394433831b5035d4) 11 :=
  by_window ([c2aa6efe008ceb6f0, cbaef5d9765ff4139] : List (Rule (edge c394433831b5035d4))).get 11 0 4 (by decide) (by decide)

def c63e9a18d705b668c : Rule (edge c83a733ab5ac60018) :=
  labelled_rule c83a733ab5ac60018 c1ab4df2ad86058b5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c15def8be5b36b7ca) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3793ff1662601de4 : Rule (edge cf9a7d0ea5ec97747) :=
  labelled_rule cf9a7d0ea5ec97747 c7a0c2f0938965eb4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c2ad95476b47dc886) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c6ff286e41b7648bc : PortOrder.Rule (edge c477bb32f9abfdfda) :=
  PortOrder.labelled c477bb32f9abfdfda (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c477bb32f9abfdfda.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca4a4d1de9f36df54 : PortOrder.Rule (edge c51efa62bcd808aa5) :=
  PortOrder.labelled c51efa62bcd808aa5 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c51efa62bcd808aa5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c73052c47939d8e99 : PortOrder.Rule (edge c0f431be9f360a8de) :=
  PortOrder.labelled c0f431be9f360a8de (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0f431be9f360a8de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccb1ef588fbe0b77e : PortOrder.Rule (edge c0b744f6ae99aff87) :=
  PortOrder.labelled c0b744f6ae99aff87 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0b744f6ae99aff87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c607e40960dfb65f0 : PortOrder.Rule (edge cd3c459e871ab3ae3) :=
  PortOrder.labelled cd3c459e871ab3ae3 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3c459e871ab3ae3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb5673ac3564210e : PortOrder.Rule (edge cf59a4721eea35e42) :=
  PortOrder.labelled cf59a4721eea35e42 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf59a4721eea35e42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cab51b6af82611e8f : PortOrder.Rule (edge ce95451f98a2b9942) :=
  PortOrder.labelled ce95451f98a2b9942 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce95451f98a2b9942.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c11953f9ea9c350ee : PortOrder.Rule (edge c0f1bcbdf7095bb3f) :=
  PortOrder.labelled c0f1bcbdf7095bb3f (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c72fb0f4b1a8d78a1 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c72fb0f4b1a8d78a1 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c661d32e53e1d7ec7) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0f1bcbdf7095bb3f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c72fb0f4b1a8d78a1 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cbeb6ac195c2a8bec : Universal (edge cca9baa984aca59b0) 12 :=
  combine_pieces cca9baa984aca59b0 c2db9dc466ab704c7 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @c9318bd7c00bb9b37) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc2e642c5d14cd088 : Rule (edge c505d8983b6d8b4f7) :=
  labelled_rule c505d8983b6d8b4f7 c1fbf6d32ad0cb882 c6c3f2b04ab1b9833 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @cb9ea8b28f7e03af2) (by exact @cd8cc5cce188ebfa8) (by decide) (by decide)

theorem cb1f2ff231e6fe20a : Universal (edge ccb5f53556ab892c4) 15 :=
  by_window ([cf970344be96aa422, c28460bd88eb4b67d] : List (Rule (edge ccb5f53556ab892c4))).get 15 5 0 (by decide) (by decide)

theorem cb5f9bff65aff33bc : Universal (edge cc8ae086107014b1b) 17 :=
  by_window ([cca955c1c75af0185, cf79a183565de6388] : List (Rule (edge cc8ae086107014b1b))).get 17 6 0 (by decide) (by decide)

def c43a4df8991b19639 : Rule (edge c725557365fc08635) :=
  labelled_rule c725557365fc08635 c6908af8c87dfe9b6 c9cc955fbd41ceaf5 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @ce1670aebeca749ba) (by decide) (by decide)

theorem c075cdf4b0f03a9e1 : Universal (edge c39315d2811f7a033) 20 :=
  combine_pieces c39315d2811f7a033 c014a5221047c15a2 c72fb0f4b1a8d78a1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @cc8b27ec988f3f5f0) (by exact @c661d32e53e1d7ec7) (by decide) (by decide)

theorem c75dcfb860469c3c9 : Universal (edge cfabf28dfd73f17ab) 19 :=
  by_window ([cb860be86f7d4d842, c0f7cb5665d252a6c] : List (Rule (edge cfabf28dfd73f17ab))).get 19 7 0 (by decide) (by decide)

theorem c5a5f8c13bd52bd7b : Universal (edge ced01a567011fdf34) 17 :=
  LeafCertificates.relabel ced01a567011fdf34 c7f13429e1eb0beed ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c0659eced263881d7) (by decide)

noncomputable def c88e284d6aba21017 : PortOrder.Rule (edge cc091b0f0f4f4b4af) :=
  PortOrder.labelled cc091b0f0f4f4b4af (PortOrder.four 2 0 17 0) (PortOrder.four 2 0 19 0) (PortOrder.four 19 0 19 0)
    (PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 c52fee4e726a590b2 c506505ea77394bb5) (PortOrder.four_bounds c1fbf6d32ad0cb882 c506505ea77394bb5 c52fee4e726a590b2 c506505ea77394bb5 (by exact @cb9ea8b28f7e03af2) (by exact @c7227043c9b76d235) (by exact @cacffcf1c4c19adf4) (by exact @c7227043c9b76d235))
    c6d782060984f12cc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc091b0f0f4f4b4af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 c52fee4e726a590b2 c506505ea77394bb5) p)) (c6d782060984f12cc e.1) (c6d782060984f12cc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

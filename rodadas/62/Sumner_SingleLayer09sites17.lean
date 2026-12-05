import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x08
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c0f1d83ee39e01a5f : Universal (edge c0063e642775367d3) 24 :=
  by_window ([c2281a003b7876a86, c9548836ce217f4e8, caa0b7c050f6872fc] : List (Rule (edge c0063e642775367d3))).get 24 0 12 (by decide) (by decide)

def c972e730d4f877233 : Rule (edge c6a19cc5c958ef656) :=
  labelled_rule c6a19cc5c958ef656 c506505ea77394bb5 c0063e642775367d3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c0f1d83ee39e01a5f) (by decide) (by decide)

theorem c05c4952c0bd0ac47 : Universal (edge c6a19cc5c958ef656) 29 :=
  by_window ([c9e7828198f60bdaa, c972e730d4f877233] : List (Rule (edge c6a19cc5c958ef656))).get 29 0 14 (by decide) (by decide)

theorem s6r0t0 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false 0 0) 29 :=
  SingleCatalog.placed _ c6a19cc5c958ef656 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c05c4952c0bd0ac47) (by decide)

def ce6e58ba29cacd128 : Rule (edge c67dc02148c4f7f35) :=
  labelled_rule c67dc02148c4f7f35 c506505ea77394bb5 c2c9e3bc804538b83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c2a426c47c704ea04) (by decide) (by decide)

theorem c565995d96d57b622 : Universal (edge c67dc02148c4f7f35) 24 :=
  by_window ([c84883c186acfaa5c, ce6e58ba29cacd128, c5bc8d12bb9f59c3f] : List (Rule (edge c67dc02148c4f7f35))).get 24 0 12 (by decide) (by decide)

def cd1eecb6b056c3522 : Rule (edge c3dc710a3820bbfdb) :=
  labelled_rule c3dc710a3820bbfdb c506505ea77394bb5 c67dc02148c4f7f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c565995d96d57b622) (by decide) (by decide)

theorem c9049956894d97994 : Universal (edge c3dc710a3820bbfdb) 28 :=
  by_window ([c2e2df6bf87ead9e7, cd1eecb6b056c3522, cb24f02a340d6de92] : List (Rule (edge c3dc710a3820bbfdb))).get 28 0 14 (by decide) (by decide)

def c26daf76dcfd16d11 : Rule (edge c938bd8e8bf9f6715) :=
  labelled_rule c938bd8e8bf9f6715 c506505ea77394bb5 c3dc710a3820bbfdb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c9049956894d97994) (by decide) (by decide)

theorem c873dd9dfb655cc8c : Universal (edge c938bd8e8bf9f6715) 31 :=
  by_window ([c5cb86dc5890af2d3, c26daf76dcfd16d11, cd3256a6b2dd037e1] : List (Rule (edge c938bd8e8bf9f6715))).get 31 0 15 (by decide) (by decide)

theorem s6r1t0 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false 1 0) 31 :=
  SingleCatalog.placed _ c938bd8e8bf9f6715 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c873dd9dfb655cc8c) (by decide)

def c3c16ae7a3f57265e : Rule (edge c6f15ec0aeb47dee0) :=
  labelled_rule c6f15ec0aeb47dee0 c506505ea77394bb5 caa810bd72bf2f8d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb85dbfc00f9540bc) (by decide) (by decide)

theorem c2be3311352ee2eda : Universal (edge c6f15ec0aeb47dee0) 26 :=
  by_window ([c11cfd6bc5bfaa1b3, c3c16ae7a3f57265e, cec1c8157beb53fbd] : List (Rule (edge c6f15ec0aeb47dee0))).get 26 0 13 (by decide) (by decide)

def c3a5bb4e9c7372905 : Rule (edge cd0ff8b9cfd17bfc9) :=
  labelled_rule cd0ff8b9cfd17bfc9 c506505ea77394bb5 c6f15ec0aeb47dee0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c2be3311352ee2eda) (by decide) (by decide)

theorem ce8bb8413c9bddad6 : Universal (edge cd0ff8b9cfd17bfc9) 30 :=
  by_window ([c68c4f5e9cf0e8e25, c3a5bb4e9c7372905, c6191cfffa3b9d370] : List (Rule (edge cd0ff8b9cfd17bfc9))).get 30 0 15 (by decide) (by decide)

def cecb82979fe4ee953 : Rule (edge caf24061aaf4b631a) :=
  labelled_rule caf24061aaf4b631a c506505ea77394bb5 cd0ff8b9cfd17bfc9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @ce8bb8413c9bddad6) (by decide) (by decide)

theorem cd488c8eb6b949785 : Universal (edge caf24061aaf4b631a) 33 :=
  ScoreSeed.by_scores ([cbb5c0c3cb5ddbe90, c73299c193ab5c5b0, cecb82979fe4ee953, ca3eab1f6ee4f4a12, ccb44937c1eeae306] : List (Rule (edge caf24061aaf4b631a))).get 33 14 16 (by decide) c726c928de47bc4b4

theorem s6r2t0 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false 2 0) 33 :=
  SingleCatalog.placed _ caf24061aaf4b631a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cd488c8eb6b949785) (by decide)

def ced4bbbae526ac47a : Rule (edge ca4a2bdaf966b5c6f) :=
  labelled_rule ca4a2bdaf966b5c6f c506505ea77394bb5 c95db5e0185c2200b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cb26d92e7ed5b4bef) (by decide) (by decide)

theorem cab38e3f7818760f9 : Universal (edge ca4a2bdaf966b5c6f) 14 :=
  by_window ([c8eebf12a8513378c, ced4bbbae526ac47a, cabf2c8032bbac570] : List (Rule (edge ca4a2bdaf966b5c6f))).get 14 0 6 (by decide) (by decide)

theorem ccf283c53cc7b04c4 : Universal (edge c80459f6b98bd8c15) 14 :=
  combine_pieces c80459f6b98bd8c15 ca4a2bdaf966b5c6f c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    14 1 (by exact @cab38e3f7818760f9) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c94475bf703a70a8c : Rule (edge c4eeacf4c40375f8a) :=
  labelled_rule c4eeacf4c40375f8a c80459f6b98bd8c15 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @ccf283c53cc7b04c4) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c7ed3b3988baa7d4a : Universal (edge c18e0e0820c91adb1) 12 :=
  combine_pieces c18e0e0820c91adb1 c95db5e0185c2200b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @cb26d92e7ed5b4bef) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce629bf45bdbf8d00 : Rule (edge c7d12a2d41ecffa9f) :=
  labelled_rule c7d12a2d41ecffa9f c18e0e0820c91adb1 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 3 (by exact @c7ed3b3988baa7d4a) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c2eab6dd1cea806c3 : Universal (edge c499aeb685a75b23e) 20 :=
  by_window ([c1f07662ef4002f49, c260a4d0e6f5a5ece] : List (Rule (edge c499aeb685a75b23e))).get 20 0 10 (by decide) (by decide)

def c223cc8cde71da42a : Rule (edge c7d12a2d41ecffa9f) :=
  labelled_rule c7d12a2d41ecffa9f c506505ea77394bb5 c499aeb685a75b23e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c2eab6dd1cea806c3) (by decide) (by decide)

theorem c573a07a2927c2174 : Universal (edge c7d12a2d41ecffa9f) 22 :=
  ScoreSeed.by_scores ([c00dd1a1e17cd1ccb, c742f425e08cb7261, ce629bf45bdbf8d00, c223cc8cde71da42a, c532eee66f3c4e8ff] : List (Rule (edge c7d12a2d41ecffa9f))).get 22 10 11 (by decide) c885af73a12dfeaa3

def c33dc9925bfe069da : Rule (edge c4eeacf4c40375f8a) :=
  labelled_rule c4eeacf4c40375f8a c506505ea77394bb5 c7d12a2d41ecffa9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c573a07a2927c2174) (by decide) (by decide)

theorem cb7c445256bd9c0c0 : Universal (edge c4eeacf4c40375f8a) 24 :=
  ScoreSeed.by_scores ([ce851ad5ab544355d, c393df8286e0df147, c94475bf703a70a8c, c33dc9925bfe069da, c18a9cc0831fc600e] : List (Rule (edge c4eeacf4c40375f8a))).get 24 10 12 (by decide) c05fa1bb9b870f186

def c5af97e46909e68e3 : Rule (edge cd2b71e5ea85acf40) :=
  labelled_rule cd2b71e5ea85acf40 c506505ea77394bb5 c4eeacf4c40375f8a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cb7c445256bd9c0c0) (by decide) (by decide)

theorem c4c57b4577786fb2c : Universal (edge cd2b71e5ea85acf40) 26 :=
  by_window ([c35442afa3926c624, c5af97e46909e68e3, c53b17c5ef18439b4, c22ed04f8a21fc783] : List (Rule (edge cd2b71e5ea85acf40))).get 26 0 13 (by decide) (by decide)

def cad0ee8f30cdd3626 : Rule (edge cb578b154ffca4c93) :=
  labelled_rule cb578b154ffca4c93 c506505ea77394bb5 cd2b71e5ea85acf40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c4c57b4577786fb2c) (by decide) (by decide)

theorem cc8220c25f7c25b94 : Universal (edge cb578b154ffca4c93) 31 :=
  by_window ([cebb53b2684b72b40, cad0ee8f30cdd3626, c76130adf3958147e] : List (Rule (edge cb578b154ffca4c93))).get 31 0 14 (by decide) (by decide)

theorem s6r0t1 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false 0 1) 31 :=
  SingleCatalog.placed _ cb578b154ffca4c93 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cc8220c25f7c25b94) (by decide)

def c0f5ee496ecc94f03 : Rule (edge c9600e77c83bb3bb4) :=
  labelled_rule c9600e77c83bb3bb4 c80459f6b98bd8c15 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 3)]).get
    14 4 (by exact @ccf283c53cc7b04c4) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c93b4ad15c8f390fb : Rule (edge ce856827bc66cb233) :=
  labelled_rule ce856827bc66cb233 c18e0e0820c91adb1 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 3)]).get
    12 4 (by exact @c7ed3b3988baa7d4a) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c139804e2e632f334 : Universal (edge ce856827bc66cb233) 24 :=
  by_window ([c9854cdea0c465087, c93b4ad15c8f390fb] : List (Rule (edge ce856827bc66cb233))).get 24 12 0 (by decide) (by decide)

def c1cfde20361127163 : Rule (edge c9600e77c83bb3bb4) :=
  labelled_rule c9600e77c83bb3bb4 c506505ea77394bb5 ce856827bc66cb233 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c139804e2e632f334) (by decide) (by decide)

theorem c50e76c42b9befbae : Universal (edge c9600e77c83bb3bb4) 26 :=
  ScoreSeed.by_scores ([c89ed833abafbcb3e, c7950a1ca2a79b474, c0f5ee496ecc94f03, c1cfde20361127163, c3547c023cb0f88be] : List (Rule (edge c9600e77c83bb3bb4))).get 26 12 14 (by decide) c6d0c331c57fdaa14

def c898562b453013f2e : Rule (edge cddfaa4c025573be2) :=
  labelled_rule cddfaa4c025573be2 c506505ea77394bb5 c9600e77c83bb3bb4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c50e76c42b9befbae) (by decide) (by decide)

theorem c37a83fb42b33c2dc : Universal (edge cddfaa4c025573be2) 28 :=
  ScoreSeed.by_scores ([c6e8a4b787db86893, ccc9f47bf5b5d3b0b, cc9a25cac3af12717, c898562b453013f2e, c5a406ed3dde76d79, cb2b24ba3dd9ba800] : List (Rule (edge cddfaa4c025573be2))).get 28 12 14 (by decide) c497ee50630a336c3

def c2dec6e8ceeb4604f : Rule (edge ccf6b599e82720d90) :=
  labelled_rule ccf6b599e82720d90 c506505ea77394bb5 cddfaa4c025573be2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c37a83fb42b33c2dc) (by decide) (by decide)

theorem cd44bca72d10759a0 : Universal (edge ccf6b599e82720d90) 33 :=
  by_window ([cbd904bc78d5cdc5c, c2dec6e8ceeb4604f, cde16a372b6afb66d] : List (Rule (edge ccf6b599e82720d90))).get 33 0 16 (by decide) (by decide)

theorem s6r1t1 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false 1 1) 33 :=
  SingleCatalog.placed _ ccf6b599e82720d90 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cd44bca72d10759a0) (by decide)

theorem s6proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false r t)
    (29+2*r+2*t+s6cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s6cost r t)
  unfold s6cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s6r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s6r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s6r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s6r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s6r1t1 R ht
  exact s6tail r t _ (by omega) (by omega) R ht

noncomputable def s6 : SingleCatalog.Site :=
  ⟨"c16-028354083",c6a19cc5c958ef656,8,false,s6cost,1,s6cap,fun r t => by exact @s6proved r t⟩

theorem s7pruned (j e : ℕ) (small : 12+j<18) (enough : s7coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2d6c4da6ac8dcdec) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb17bdafdc81799c7 (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([]).get) false (by decide) (by decide) (by exact @cb7ecbcef46db8235) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20517e386eb6972d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c32a3ac15e592ecd0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c37596ef27bac9591 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca8f1f026dd009040) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0c59805b8fe1411d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c5c9bbebfab81b36d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd78db94fea1a59e7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cc933f48c429ae6cf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1c2df4e77f9085c2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @ccc0a258e16ea8d50) (by omega)

theorem s7tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s7coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6a19cc5c958ef656)) (p:=12) (edge c2d6c4da6ac8dcdec) {0} 3 ⟨s7labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge c2d6c4da6ac8dcdec) {0} (by exact @c08830770f24c670b)
    (by omega) (by decide) (fun h => by exact @s7pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s7r0t0 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c6a19cc5c958ef656 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c05c4952c0bd0ac47) (by decide)

theorem c8d46c276161a4d6b : Universal (edge c6a19cc5c958ef656) 27 :=
  by_window ([cee9d8f820351f328, ccc1a5c9031ab7446, c972e730d4f877233] : List (Rule (edge c6a19cc5c958ef656))).get 27 0 13 (by decide) (by decide)

def c87bd7d0fa666ac35 : Rule (edge ce677a5f2b47fd699) :=
  labelled_rule ce677a5f2b47fd699 c506505ea77394bb5 c6a19cc5c958ef656 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c8d46c276161a4d6b) (by decide) (by decide)

theorem c8b132e890c438d4e : Universal (edge ce677a5f2b47fd699) 31 :=
  by_window ([cf783ffeca6715700, cf9b325c5989174d3, c87bd7d0fa666ac35] : List (Rule (edge ce677a5f2b47fd699))).get 31 0 13 (by decide) (by decide)

theorem s7r1t0 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 12 true 1 0) 31 :=
  SingleCatalog.placed _ ce677a5f2b47fd699 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c8b132e890c438d4e) (by decide)

theorem s7r0t1 : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 12 true 0 1) 31 :=
  SingleCatalog.placed _ ca3322ddf9a521679 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c157268363f3392fd) (by decide)

theorem s7proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 12 true r t)
    (29+2*r+2*t+s7cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6a19cc5c958ef656) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s7cost r t)
  unfold s7cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s7r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s7r1t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s7r0t1 R ht
  exact s7tail r t _ (by omega) (by omega) R ht

noncomputable def s7 : SingleCatalog.Site :=
  ⟨"c16-028354083",c6a19cc5c958ef656,12,true,s7cost,1,s7cap,fun r t => by exact @s7proved r t⟩

theorem s11tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s11coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6a2505fd8347b53d)) (p:=10) (edge cdc72c5d2f5cf6419) {1} 3 ⟨s11labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cdc72c5d2f5cf6419) {1} (by exact @ccd996646cabe4c4b)
    (by omega) (by decide) (fun h => by exact @s11pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s11proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true r t)
    (29+2*r+2*t+s11cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s11cost r t)
  unfold s11cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s11r0t2 R ht
  exact s11tail r t _ (by omega) (by omega) R ht

noncomputable def s11 : SingleCatalog.Site :=
  ⟨"c16-028560323",c6a2505fd8347b53d,10,true,s11cost,0,s11cap,fun r t => by exact @s11proved r t⟩

theorem s39pruned (j e : ℕ) (small : 12+j<22) (enough : s39coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4ac4039edefebcb2) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf4902d6a8cc42678 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ca153b4e09c546a48) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c92bb701aa1eaebb0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c296680232a021c24) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd89c2dcc67e32504 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c80d48bcb52c0674f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20b2a541651ff80e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9055dada686cac79) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbcc8636216fce5f9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cf44051b0614fab91) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caf293434fb90a9a6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cd85f707dc60cdb8b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c57d0dfabeaed50d9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c4a1742e5d996ca71) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdeb061173c41f7b5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @caf40b887a775989b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c80dd656dd0de2710 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c0d71414e9193ebc9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6e8cb67a7235a050 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c51ee9a7cc89ad080) (by omega)

theorem s39tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s39coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cf9bb9c57d77f7e2c)) (p:=3) (edge c4ac4039edefebcb2) {2} 3 ⟨s39labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c4ac4039edefebcb2) {2} (by exact @cc965c9300f7543f4)
    (by omega) (by decide) (fun h => by exact @s39pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s39r2t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 2 0) 33 :=
  SingleCatalog.placed _ c38eabd4c8a843d1a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c359562f8858f5640) (by decide)

theorem s39r3t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 3 0) 35 :=
  SingleCatalog.placed _ c17697cd87351b6cf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cd592ab849adf28b6) (by decide)

theorem s39r4t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 4 0) 37 :=
  SingleCatalog.placed _ cbe62eb7125aa2ca5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c3786cc7afffca514) (by decide)

theorem cd0002673c20cf62b : Universal (edge cb7677a9283a4c20d) 39 :=
  ScoreSeed.by_scores ([c8560ef8dfff5f9a3, ce096b3a2000e8cab, cb2fe6d384f9facf5] : List (Rule (edge cb7677a9283a4c20d))).get 39 17 21 (by decide) (PortOrder.turn_middle (D:=edge cb7677a9283a4c20d) (E:=edge cc5bb15779193c9c5) (by decide) c4539563bef244ebe (by decide))

theorem s39r5t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 5 0) 39 :=
  SingleCatalog.placed _ cb7677a9283a4c20d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd0002673c20cf62b) (by decide)

theorem cac3dac060d903d7d : Universal (edge c451c616be1606e5c) 23 :=
  combine_pieces c451c616be1606e5c c853f10b8127efa22 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 11 (by exact @cd5499aeca367c922) (by exact @caebbbf057151104b) (by decide) (by decide)

def c986a212dd0f82b71 : Rule (edge c89697c3b8de60a36) :=
  labelled_rule c89697c3b8de60a36 c451c616be1606e5c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    23 0 (by exact @cac3dac060d903d7d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce41026ce559a2191 : Universal (edge c89697c3b8de60a36) 41 :=
  ScoreSeed.by_scores ([c986a212dd0f82b71, c85ea33ab619204a8, c4e58ce8b2634514f] : List (Rule (edge c89697c3b8de60a36))).get 41 18 21 (by decide) (PortOrder.turn_middle (D:=edge c89697c3b8de60a36) (E:=edge c37b333b5cc4e2777) (by decide) c7c1d06848813876c (by decide))

theorem s39r6t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 6 0) 41 :=
  SingleCatalog.placed _ c89697c3b8de60a36 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ce41026ce559a2191) (by decide)

theorem s39r1t1 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 1 1) 33 :=
  SingleCatalog.placed _ cf198b25b02367e28 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ccdf661d68f9f737c) (by decide)

theorem s39r2t1 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 2 1) 35 :=
  SingleCatalog.placed _ c1adcc1814e0bb7e9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c623fa6f496f9a393) (by decide)

theorem s39r3t1 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 3 1) 37 :=
  SingleCatalog.placed _ ca10e7b0edbb31585 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cc8aa2139f457a8f2) (by decide)

def c8962b8d54b425b89 : Rule (edge c2686d1a82310797c) :=
  labelled_rule c2686d1a82310797c c0313f4ad0839dc04 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @ca57af5b3476bf2ea) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb0c313e84cb3bc5c : Universal (edge c2686d1a82310797c) 39 :=
  ScoreSeed.by_scores ([c8962b8d54b425b89, c91347a019d1f7c25, c65e29e3394a06c6f] : List (Rule (edge c2686d1a82310797c))).get 39 17 21 (by decide) cbf8c6eb32c636ef5

theorem s39r4t1 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 4 1) 39 :=
  SingleCatalog.placed _ c2686d1a82310797c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb0c313e84cb3bc5c) (by decide)

theorem c8b0466ca566193b1 : Universal (edge c7b754f1e0708c543) 33 :=
  ScoreSeed.by_scores ([c028395d87ba1506d, c47222e5c914523db] : List (Rule (edge c7b754f1e0708c543))).get 33 14 19 (by decide) cff0adb808647274a

theorem s39r0t2 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 0 2) 33 :=
  SingleCatalog.placed _ c7b754f1e0708c543 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c8b0466ca566193b1) (by decide)

def cf302d5c4cd365059 : Rule (edge cc2004a642875c8f3) :=
  labelled_rule cc2004a642875c8f3 c506505ea77394bb5 c1104ecd3335fbbb6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cbc07a3031f3c5753) (by decide) (by decide)

theorem c867bfdea31d74882 : Universal (edge cc2004a642875c8f3) 35 :=
  ScoreSeed.by_scores ([c6f3083f6ab7e0ab3, cf302d5c4cd365059] : List (Rule (edge cc2004a642875c8f3))).get 35 15 19 (by decide) c774563c17717dc4b

theorem s39r1t2 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 1 2) 35 :=
  SingleCatalog.placed _ cc2004a642875c8f3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c867bfdea31d74882) (by decide)

theorem s39r2t2 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 2 2) 37 :=
  SingleCatalog.placed _ caedfcd7d4a61e114 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c491ba9958ac30cfd) (by decide)

theorem c0657dfe55929597b : Universal (edge c7c50a2baee33cb89) 35 :=
  ScoreSeed.by_scores ([cf4d06281a718a128, c5c2e47e742775060] : List (Rule (edge c7c50a2baee33cb89))).get 35 15 19 (by decide) c0b5085b839af3d0a

theorem s39r0t3 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 0 3) 35 :=
  SingleCatalog.placed _ c7c50a2baee33cb89 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c0657dfe55929597b) (by decide)

theorem s39proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true r t)
    (29+2*r+2*t+s39cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s39cost r t)
  unfold s39cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s39r0t3 R ht
  exact s39tail r t _ (by omega) (by omega) R ht

noncomputable def s39 : SingleCatalog.Site :=
  ⟨"c16-118500073",cf9bb9c57d77f7e2c,3,true,s39cost,0,s39cap,fun r t => by exact @s39proved r t⟩

def c0719a1e636f9c609 : Rule (edge c5c37465d5e313b1d) :=
  labelled_rule c5c37465d5e313b1d cc5f3b7d1a4ea44a3 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    16 0 (by exact @c541180e67abf6796) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4e1d5e30d9e520d7 : Universal (edge c5c37465d5e313b1d) 19 :=
  by_window ([c494c6f3c9789dddf, c0719a1e636f9c609, c84ed06e0ce45d623, c360a940b2b12ef44] : List (Rule (edge c5c37465d5e313b1d))).get 19 8 0 (by decide) (by decide)

theorem s83tail (r t e : ℕ) (degree : 4≤r+2*t+e) (core : s83coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c4a4f83caaf5b1981))) (p:=8) (edge c5c37465d5e313b1d) {7} 3 ⟨s83labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=19) (a:=3+r) (extra:=e) (edge c5c37465d5e313b1d) {7} (by exact @c4e1d5e30d9e520d7)
    (by omega) (by decide) (fun h => by exact @s83pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def cebac777b432f0a6a : Rule (edge cf41aeb1f146e7fa0) :=
  labelled_rule cf41aeb1f146e7fa0 cf6e31052a120d75e c06d75dfb9108dd30 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @c7a9b827b73cf5980) (by exact @c54a5f26d3bbe857e) (by decide) (by decide)

theorem cd5208e7a147bc2f8 : Universal (edge cd2b5b60da6b1bfcc) 12 :=
  by_window ([c3632eb5440ec346d, cc57599f7c8720794] : List (Rule (edge cd2b5b60da6b1bfcc))).get 12 6 0 (by decide) (by decide)

def cb340078ebf4f69fd : Rule (edge c77d41f9b33101ba5) :=
  labelled_rule c77d41f9b33101ba5 c506505ea77394bb5 cd2b5b60da6b1bfcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cd5208e7a147bc2f8) (by decide) (by decide)

theorem c85a5dfe95240e656 : Universal (edge c77d41f9b33101ba5) 14 :=
  by_window ([c3f87947aaa6b6d0d, c33e33cf9a29c5a14, cb340078ebf4f69fd] : List (Rule (edge c77d41f9b33101ba5))).get 14 0 7 (by decide) (by decide)

def c6ea9fabab84ec877 : Rule (edge cf41aeb1f146e7fa0) :=
  labelled_rule cf41aeb1f146e7fa0 c506505ea77394bb5 c77d41f9b33101ba5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c85a5dfe95240e656) (by decide) (by decide)

theorem cf2fbd2e3632cf487 : Universal (edge cf41aeb1f146e7fa0) 16 :=
  by_window ([cf0c25368f504ed60, cebac777b432f0a6a, c6ea9fabab84ec877] : List (Rule (edge cf41aeb1f146e7fa0))).get 16 0 8 (by decide) (by decide)

def cf7b32c88c4295f1d : Rule (edge c8663da26e4bb7600) :=
  labelled_rule c8663da26e4bb7600 c506505ea77394bb5 cf41aeb1f146e7fa0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cf2fbd2e3632cf487) (by decide) (by decide)

theorem ca050b6166013e38d : Universal (edge c8663da26e4bb7600) 18 :=
  by_window ([c761ec965ef90ae4e, c35e3bfa24a793670, cf7b32c88c4295f1d, ce39071ffaccd4814] : List (Rule (edge c8663da26e4bb7600))).get 18 0 8 (by decide) (by decide)

def c70f1ed5bb580a4aa : Rule (edge c91b93806298862cf) :=
  labelled_rule c91b93806298862cf c506505ea77394bb5 c8663da26e4bb7600 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ca050b6166013e38d) (by decide) (by decide)

theorem c54974d6486d3b5bc : Universal (edge c91b93806298862cf) 20 :=
  by_window ([c9ba6c7cfbaca26c9, c262c17319456cfef, c19022bbf3b33d3e5, c70f1ed5bb580a4aa] : List (Rule (edge c91b93806298862cf))).get 20 0 10 (by decide) (by decide)

def c29e552f7ecc3b16e : Rule (edge c6bb08b99ebfcf4cf) :=
  labelled_rule c6bb08b99ebfcf4cf c506505ea77394bb5 c91b93806298862cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c54974d6486d3b5bc) (by decide) (by decide)

theorem c930926419dc8de55 : Universal (edge c6bb08b99ebfcf4cf) 24 :=
  by_window ([c788efc8ae1e23c95, c29e552f7ecc3b16e, c803d3f34f9275f2b] : List (Rule (edge c6bb08b99ebfcf4cf))).get 24 0 12 (by decide) (by decide)

def c5e090eb3be1562e2 : Rule (edge c4a4f83caaf5b1981) :=
  labelled_rule c4a4f83caaf5b1981 c506505ea77394bb5 c6bb08b99ebfcf4cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c930926419dc8de55) (by decide) (by decide)

theorem c1d8808e8437abc59 : Universal (edge c4a4f83caaf5b1981) 29 :=
  by_window ([c4c522b27a407d124, c5e090eb3be1562e2, cd7bfd15d322a9715] : List (Rule (edge c4a4f83caaf5b1981))).get 29 0 13 (by decide) (by decide)

theorem s83r0t0 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false 0 0) 29 :=
  SingleCatalog.placed _ c4a4f83caaf5b1981 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c1d8808e8437abc59) (by decide)

def cf8942ae3bbf363c2 : Rule (edge cb5988f9443bbe1c5) :=
  labelled_rule cb5988f9443bbe1c5 c333a878e83ea8d96 cfec1596b3f73adbe ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @cd2bfa29d992b8bd7) (by decide) (by decide)

def cc2dfd415b74c5c12 : Rule (edge cb5988f9443bbe1c5) :=
  labelled_rule cb5988f9443bbe1c5 c318e866e782d32cc c6ac5cea186b9644f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @cd2b10acb6aa2e51b) (by decide) (by decide)

theorem cc047981997a34267 : Universal (edge cb5988f9443bbe1c5) 22 :=
  by_window ([c4ef8ab1e02a5abd8, cf8942ae3bbf363c2, c5176b75915740631, cc2dfd415b74c5c12] : List (Rule (edge cb5988f9443bbe1c5))).get 22 0 11 (by decide) (by decide)

def c0788f195a297b83b : Rule (edge c74ab1bf14be231ad) :=
  labelled_rule c74ab1bf14be231ad c506505ea77394bb5 cb5988f9443bbe1c5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cc047981997a34267) (by decide) (by decide)

def c9e450a988a900834 : Rule (edge c74ab1bf14be231ad) :=
  labelled_rule c74ab1bf14be231ad c333a878e83ea8d96 c6ac5cea186b9644f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @cd2b10acb6aa2e51b) (by decide) (by decide)

theorem c607892ff16467a6d : Universal (edge c74ab1bf14be231ad) 26 :=
  by_window ([cf59896ed753c4940, c0788f195a297b83b, c9e450a988a900834] : List (Rule (edge c74ab1bf14be231ad))).get 26 0 13 (by decide) (by decide)

def cee31d63d55f4264d : Rule (edge cb2318e47fec31bf5) :=
  labelled_rule cb2318e47fec31bf5 c506505ea77394bb5 c74ab1bf14be231ad ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c607892ff16467a6d) (by decide) (by decide)

def c2634e68f33c6f2b2 : Rule (edge cb2318e47fec31bf5) :=
  labelled_rule cb2318e47fec31bf5 c4038fb9b25c265fd c6ac5cea186b9644f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @cd2b10acb6aa2e51b) (by decide) (by decide)

theorem cffc4f35e06cda9d5 : Universal (edge cb2318e47fec31bf5) 31 :=
  by_window ([c93f85b6883692e11, cee31d63d55f4264d, c2634e68f33c6f2b2] : List (Rule (edge cb2318e47fec31bf5))).get 31 0 15 (by decide) (by decide)

theorem s83r1t0 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false 1 0) 31 :=
  SingleCatalog.placed _ cb2318e47fec31bf5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cffc4f35e06cda9d5) (by decide)

def c09fd72e15e1998bc : Rule (edge c9a140e1274c6dd26) :=
  labelled_rule c9a140e1274c6dd26 c333a878e83ea8d96 cfc4ba77b6cac9775 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @c261000d77ce9604c) (by decide) (by decide)

theorem cf8bc860e5243a6de : Universal (edge c9a140e1274c6dd26) 24 :=
  by_window ([c3269af4c8e68d3a7, ce7fc07e3d6f53c94, c09fd72e15e1998bc] : List (Rule (edge c9a140e1274c6dd26))).get 24 0 12 (by decide) (by decide)

def c32b6583606c61b2b : Rule (edge c5175c9a35d277aca) :=
  labelled_rule c5175c9a35d277aca c506505ea77394bb5 c9a140e1274c6dd26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cf8bc860e5243a6de) (by decide) (by decide)

theorem c132f254b0eeef07b : Universal (edge cc982dcc94861b84f) 20 :=
  by_window ([c5edc614fbc0c1985, c49ffe554fced5e11, cbfa0cf79713fa4ac] : List (Rule (edge cc982dcc94861b84f))).get 20 3 5 (by decide) (by decide)

def ce2f283d2b1d438d7 : Rule (edge c5175c9a35d277aca) :=
  labelled_rule c5175c9a35d277aca c333a878e83ea8d96 cc982dcc94861b84f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c132f254b0eeef07b) (by decide) (by decide)

theorem c7f26777b1156f158 : Universal (edge c5175c9a35d277aca) 28 :=
  by_window ([c2e0a52179b24d289, c32b6583606c61b2b, ce2f283d2b1d438d7] : List (Rule (edge c5175c9a35d277aca))).get 28 0 14 (by decide) (by decide)

def cf97e6da1e22cb305 : Rule (edge ca7526be13743925e) :=
  labelled_rule ca7526be13743925e c506505ea77394bb5 c5175c9a35d277aca ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c7f26777b1156f158) (by decide) (by decide)

def c206a3f3292fa77f4 : Rule (edge ca7526be13743925e) :=
  labelled_rule ca7526be13743925e c4038fb9b25c265fd cc982dcc94861b84f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c132f254b0eeef07b) (by decide) (by decide)

theorem cf36468ef400d0682 : Universal (edge ca7526be13743925e) 33 :=
  by_window ([c3c2c0cff9eb99e3c, cf97e6da1e22cb305, c206a3f3292fa77f4] : List (Rule (edge ca7526be13743925e))).get 33 0 16 (by decide) (by decide)

theorem s83r2t0 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false 2 0) 33 :=
  SingleCatalog.placed _ ca7526be13743925e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cf36468ef400d0682) (by decide)

def cd1b7b2a73b3c3c39 : Rule (edge c8063bc531bad3d79) :=
  labelled_rule c8063bc531bad3d79 cf6e31052a120d75e c17d8db8ceb1e0d70 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @c7a9b827b73cf5980) (by exact @c4b38a6543dc6d638) (by decide) (by decide)

theorem cfe135ece7d171923 : Universal (edge c8063bc531bad3d79) 19 :=
  by_window ([cd3250cb4342b5d5a, c5abd1fdad153c4b2, cd1b7b2a73b3c3c39, cc5e81c98736c4e41] : List (Rule (edge c8063bc531bad3d79))).get 19 1 9 (by decide) (by decide)

def c5f00a44abf457214 : Rule (edge c46ba0d553c82d629) :=
  labelled_rule c46ba0d553c82d629 c506505ea77394bb5 c8063bc531bad3d79 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cfe135ece7d171923) (by decide) (by decide)

def c071e1bd7caa6c731 : Rule (edge c46ba0d553c82d629) :=
  labelled_rule c46ba0d553c82d629 ca62d18ca48b3dfa8 c17d8db8ceb1e0d70 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @c0438b30a0b68fe7b) (by exact @c4b38a6543dc6d638) (by decide) (by decide)

theorem ca3704cb89ddd1b76 : Universal (edge c46ba0d553c82d629) 22 :=
  by_window ([c591fa7353507e8ee, c12a7d78409f5a8ff, c5f00a44abf457214, c071e1bd7caa6c731] : List (Rule (edge c46ba0d553c82d629))).get 22 0 11 (by decide) (by decide)

def c77f02ba666055e99 : Rule (edge c8bf289b06060f3b0) :=
  labelled_rule c8bf289b06060f3b0 c506505ea77394bb5 c46ba0d553c82d629 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ca3704cb89ddd1b76) (by decide) (by decide)

theorem c69521aed07fd803e : Universal (edge c8bf289b06060f3b0) 26 :=
  by_window ([c6a2fe8c05910e732, c77f02ba666055e99, cb0a4d154e560d877] : List (Rule (edge c8bf289b06060f3b0))).get 26 0 13 (by decide) (by decide)

def c36707ec1678e3b78 : Rule (edge c1616fb77f5ed3e7b) :=
  labelled_rule c1616fb77f5ed3e7b c506505ea77394bb5 c8bf289b06060f3b0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c69521aed07fd803e) (by decide) (by decide)

theorem ca1ea016db531e6a0 : Universal (edge c1616fb77f5ed3e7b) 31 :=
  by_window ([c56a163bcf66d50a8, c36707ec1678e3b78, cb157f6630221d358] : List (Rule (edge c1616fb77f5ed3e7b))).get 31 0 14 (by decide) (by decide)

theorem s83r0t1 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false 0 1) 31 :=
  SingleCatalog.placed _ c1616fb77f5ed3e7b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ca1ea016db531e6a0) (by decide)

def ce6654de03970ab66 : Rule (edge cce76162d110a5245) :=
  labelled_rule cce76162d110a5245 c506505ea77394bb5 cf85ac768a96b4fbf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c28e9a1560aac7d8b) (by decide) (by decide)

def c5afec38d0af1d0b9 : Rule (edge cce76162d110a5245) :=
  labelled_rule cce76162d110a5245 ca62d18ca48b3dfa8 c4ca207dca70fc15f ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @c0438b30a0b68fe7b) (by exact @c02d0d1e94f770dc9) (by decide) (by decide)

theorem c79bf1a675d945924 : Universal (edge cce76162d110a5245) 24 :=
  by_window ([ce50cb221bf3e0f7d, c1831ec6d8c06dd0f, ce6654de03970ab66, c5afec38d0af1d0b9] : List (Rule (edge cce76162d110a5245))).get 24 0 12 (by decide) (by decide)

def cce1e3d7afa5ff726 : Rule (edge c0315f75bec4ca159) :=
  labelled_rule c0315f75bec4ca159 c506505ea77394bb5 cce76162d110a5245 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c79bf1a675d945924) (by decide) (by decide)

theorem c90da4f27c93b4f88 : Universal (edge c0315f75bec4ca159) 28 :=
  by_window ([c9233fd5cbb0ef1a1, cce1e3d7afa5ff726, ccfdeb0edf7216ffa] : List (Rule (edge c0315f75bec4ca159))).get 28 0 14 (by decide) (by decide)

def cbd10ff811003bb95 : Rule (edge c763f06495293ef3c) :=
  labelled_rule c763f06495293ef3c c506505ea77394bb5 c0315f75bec4ca159 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c90da4f27c93b4f88) (by decide) (by decide)

theorem c4ff6f0b3f0f43133 : Universal (edge c763f06495293ef3c) 33 :=
  by_window ([c4f0a1c1d884c4e12, cbd10ff811003bb95, cddc34a246ba4ea32] : List (Rule (edge c763f06495293ef3c))).get 33 0 16 (by decide) (by decide)

theorem s83r1t1 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false 1 1) 33 :=
  SingleCatalog.placed _ c763f06495293ef3c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c4ff6f0b3f0f43133) (by decide)

theorem s83proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false r t)
    (29+2*r+2*t+s83cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c4a4f83caaf5b1981) 8 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s83cost r t)
  unfold s83cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s83r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s83r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s83r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s83r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s83r1t1 R ht
  exact s83tail r t _ (by omega) (by omega) R ht

noncomputable def s83 : SingleCatalog.Site :=
  ⟨"c16-224298446",c4a4f83caaf5b1981,8,false,s83cost,1,s83cap,fun r t => by exact @s83proved r t⟩

theorem cbf02c33749e4872b : Universal (edge c05d966740b369979) 24 :=
  by_window ([cad2f9949f3d45706, c366c36e5665633e8] : List (Rule (edge c05d966740b369979))).get 24 0 10 (by decide) (by decide)

def c78671eeece415235 : Rule (edge ce084beddfcdb0177) :=
  labelled_rule ce084beddfcdb0177 c506505ea77394bb5 c69ea058b3417768f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c28627f8f139adb1b) (by decide) (by decide)

theorem c262d2edfcf3da622 : Universal (edge ce084beddfcdb0177) 26 :=
  by_window ([cab5506260b194673, c78671eeece415235] : List (Rule (edge ce084beddfcdb0177))).get 26 0 11 (by decide) (by decide)

def cf64f108167aa38c5 : Rule (edge cffe79cc3280c9bb9) :=
  labelled_rule cffe79cc3280c9bb9 c506505ea77394bb5 cb179063272986e94 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c35bbd8e9fbaa944b) (by decide) (by decide)

theorem c6250844dff273e31 : Universal (edge cffe79cc3280c9bb9) 28 :=
  by_window ([c03157c218b4ea77d, cf64f108167aa38c5] : List (Rule (edge cffe79cc3280c9bb9))).get 28 0 13 (by decide) (by decide)

def c6f7c2edbdca1580c : Rule (edge c20dfc14f4078e25b) :=
  labelled_rule c20dfc14f4078e25b c506505ea77394bb5 c553dbd966ce16d06 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @caf47d1b68ee54205) (by decide) (by decide)

theorem c7bc1f7a8b9b9fb46 : Universal (edge c20dfc14f4078e25b) 30 :=
  by_window ([c6f7c2edbdca1580c, c404229a39b80a32e] : List (Rule (edge c20dfc14f4078e25b))).get 30 0 13 (by decide) (by decide)

def c74231fbdb9f756ce : Rule (edge c5da7fee669db5ccc) :=
  labelled_rule c5da7fee669db5ccc c506505ea77394bb5 c33aa539748f4953c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cdde3f3ad805de2fa) (by decide) (by decide)

theorem c4fc3dffdcae5b863 : Universal (edge c5da7fee669db5ccc) 32 :=
  by_window ([c74231fbdb9f756ce, ce65d0d4b911ffbc8] : List (Rule (edge c5da7fee669db5ccc))).get 32 0 13 (by decide) (by decide)

def cb1269e0dda69e672 : Rule (edge c2448941b4c789d73) :=
  labelled_rule c2448941b4c789d73 c506505ea77394bb5 cfd5c3fe33321ec0a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c34813226b8e0ef1c) (by decide) (by decide)

theorem c45c5e39604512e16 : Universal (edge c2448941b4c789d73) 34 :=
  by_window ([cb1269e0dda69e672, c6c00ee0c46eaeb8f] : List (Rule (edge c2448941b4c789d73))).get 34 0 13 (by decide) (by decide)

theorem s84pruned (j e : ℕ) (small : 12+j<18) (enough : s84coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c623e142232f066d9) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c05d966740b369979 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cbf02c33749e4872b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce084beddfcdb0177 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c262d2edfcf3da622) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cffe79cc3280c9bb9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c6250844dff273e31) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20dfc14f4078e25b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7bc1f7a8b9b9fb46) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5da7fee669db5ccc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c4fc3dffdcae5b863) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2448941b4c789d73 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c45c5e39604512e16) (by omega)

theorem s84tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s84coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c4a4f83caaf5b1981)) (p:=12) (edge c623e142232f066d9) {7} 3 ⟨s84labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge c623e142232f066d9) {7} (by exact @c5ae8c9051b713fa6)
    (by omega) (by decide) (fun h => by exact @s84pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s84r0t0 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c4a4f83caaf5b1981 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c1d8808e8437abc59) (by decide)

def c996d930c6372fe02 : Rule (edge cf3c36bb66a1d201a) :=
  labelled_rule cf3c36bb66a1d201a c506505ea77394bb5 c82bd91087f495efc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c36ae2d58b90d3a40) (by decide) (by decide)

theorem c3867e76f6484391c : Universal (edge cf3c36bb66a1d201a) 24 :=
  by_window ([c415c5fc49d554895, c0eaba1f927dfb067, c996d930c6372fe02] : List (Rule (edge cf3c36bb66a1d201a))).get 24 0 10 (by decide) (by decide)

def c74e17c35da02af92 : Rule (edge c69b52304f0cff345) :=
  labelled_rule c69b52304f0cff345 c506505ea77394bb5 cf3c36bb66a1d201a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c3867e76f6484391c) (by decide) (by decide)

theorem cc6957f774259a637 : Universal (edge c69b52304f0cff345) 27 :=
  by_window ([c6c899bd8c05d5a5f, cb11012ab6adc8ff5, c74e17c35da02af92] : List (Rule (edge c69b52304f0cff345))).get 27 0 12 (by decide) (by decide)

def cd1795c09e4c8c126 : Rule (edge ca57ea07b358367a9) :=
  labelled_rule ca57ea07b358367a9 c506505ea77394bb5 c69b52304f0cff345 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @cc6957f774259a637) (by decide) (by decide)

theorem c95a6cbd6084537b6 : Universal (edge ca57ea07b358367a9) 31 :=
  by_window ([c71dcfbf57d1ae416, c07e7db8458dd8fc2, cd1795c09e4c8c126] : List (Rule (edge ca57ea07b358367a9))).get 31 0 13 (by decide) (by decide)

theorem s84r1t0 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true 1 0) 31 :=
  SingleCatalog.placed _ ca57ea07b358367a9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c95a6cbd6084537b6) (by decide)

theorem cdbb376b13766a048 : Universal (edge c6c325a96f8820557) 33 :=
  by_window ([c0abf75af98d3be5b, cd7ed1099b60eaf63] : List (Rule (edge c6c325a96f8820557))).get 33 10 0 (by decide) (by decide)

theorem s84r2t0 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c6c325a96f8820557 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cdbb376b13766a048) (by decide)

def cc03a4f181e025de6 : Rule (edge c287ffb62d3d7102b) :=
  labelled_rule c287ffb62d3d7102b c333a878e83ea8d96 c69ea058b3417768f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c28627f8f139adb1b) (by decide) (by decide)

theorem c52cdb7e50eeef466 : Universal (edge c287ffb62d3d7102b) 31 :=
  by_window ([c3d4ca822c787715d, cc03a4f181e025de6] : List (Rule (edge c287ffb62d3d7102b))).get 31 3 13 (by decide) (by decide)

theorem s84r0t1 : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c287ffb62d3d7102b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c52cdb7e50eeef466) (by decide)

theorem s84proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true r t)
    (29+2*r+2*t+s84cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c4a4f83caaf5b1981) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s84cost r t)
  unfold s84cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s84r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s84r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s84r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s84r0t1 R ht
  exact s84tail r t _ (by omega) (by omega) R ht

noncomputable def s84 : SingleCatalog.Site :=
  ⟨"c16-224298446",c4a4f83caaf5b1981,12,true,s84cost,0,s84cap,fun r t => by exact @s84proved r t⟩

theorem s91pruned (j e : ℕ) (small : 12+j<20) (enough : s91coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cd9bdb2d9f8d6c7ab) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c17de6738a325accf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cc280edc5b7e76b65) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c03fb51eef055ce64 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf069cc2fcfeca19c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9b9579bdad570d81 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c03244884e46234e6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1decba2427675a61 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb8a4b4493769b34f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc506c70eafd4b402 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5a7fe2b9d25108c1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c303146e2a0722f99 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c9adb9a1243baadc1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c497bfca60ff3b8f4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cc6233f1f039b05b6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6ffbb24cca71632e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c6896d579ab9df0f2) (by omega)

theorem s91tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s91coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c45ed9493ae589c13)) (p:=9) (edge cd9bdb2d9f8d6c7ab) {0} 3 ⟨s91labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cd9bdb2d9f8d6c7ab) {0} (by exact @c2ca9ac2bdb166711)
    (by omega) (by decide) (fun h => by exact @s91pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s91proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true r t)
    (29+2*r+2*t+s91cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c45ed9493ae589c13) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s91cost r t)
  unfold s91cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s91r0t2 R ht
  exact s91tail r t _ (by omega) (by omega) R ht

noncomputable def s91 : SingleCatalog.Site :=
  ⟨"c16-226807540",c45ed9493ae589c13,9,true,s91cost,0,s91cap,fun r t => by exact @s91proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

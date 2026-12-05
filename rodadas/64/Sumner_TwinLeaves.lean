import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_TwinArm

namespace SumnerLocal.ThreeArmBounds.Pivot.TwinLeaves
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def leafOn (G : Edges 16) (p : Fin 16) (outgoing : Bool) (v : Fin 16) : Bool :=
  let e := if outgoing then (v,p) else (p,v)
  decide (v≠p) && G.contains e &&
    G.all (fun z => (z.1 != v && z.2 != v) || z == e)

structure Marks (G : Edges 16) (p : Fin 16) (outgoing : Bool) where
  leaves : Fin 3 → Fin 16
  inj : Function.Injective leaves
  apart : ∀ i,p ≠ leaves i
  pendant : ∀ i,leafOn G p outgoing (leaves i)=true
  swap : ∀ i j,G.all (fun e => decide
    (edge G (Equiv.swap (leaves i) (leaves j) e.1) (Equiv.swap (leaves i) (leaves j) e.2)))=true

noncomputable def m0 : Marks SingleBranchCases.c6e3aef26e7d01523 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m1 : Marks SingleBranchCases.c0c10ec930310bd15 8 false :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m2 : Marks SingleBranchCases.c0c10ec930310bd15 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m3 : Marks SingleBranchCases.c9cf4c5c71e9cc0c3 8 false :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m4 : Marks SingleBranchCases.c9cf4c5c71e9cc0c3 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m5 : Marks SingleBranchCases.cfc24130867a3bf99 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m6 : Marks SingleBranchCases.c6a19cc5c958ef656 8 false :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m7 : Marks SingleBranchCases.c6a19cc5c958ef656 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m8 : Marks SingleBranchCases.cd750eea381e97f3d 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m9 : Marks SingleBranchCases.ccf3d6688d8d1faec 10 true :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m10 : Marks SingleBranchCases.c6a2505fd8347b53d 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m11 : Marks SingleBranchCases.c6a2505fd8347b53d 10 true :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m12 : Marks SingleBranchCases.c9bf4c81222ac0f5a 2 true :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m13 : Marks SingleBranchCases.c9bf4c81222ac0f5a 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m14 : Marks SingleBranchCases.c9bf4c81222ac0f5a 10 true :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m15 : Marks SingleBranchCases.c7738d53ab22aa331 10 true :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m16 : Marks SingleBranchCases.c733d430da75a704e 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m17 : Marks SingleBranchCases.c733d430da75a704e 10 true :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m18 : Marks SingleBranchCases.c32d6cf5ecb249391 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m19 : Marks SingleBranchCases.cdded49ff8987272c 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m20 : Marks SingleBranchCases.c1bffbaa4fe1b7989 2 true :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m21 : Marks SingleBranchCases.c1bffbaa4fe1b7989 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m22 : Marks SingleBranchCases.c3bc113bda2ecbdfb 2 true :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m23 : Marks SingleBranchCases.c3bc113bda2ecbdfb 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m24 : Marks SingleBranchCases.c7dc30c9306f098aa 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m25 : Marks SingleBranchCases.ca925825b7c928a1f 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m26 : Marks SingleBranchCases.c457b5b1d416396f5 2 true :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m27 : Marks SingleBranchCases.c457b5b1d416396f5 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m28 : Marks SingleBranchCases.ce743d932832b32d2 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m29 : Marks SingleBranchCases.ce743d932832b32d2 6 false :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m30 : Marks SingleBranchCases.c9a2f05b087a0f332 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m31 : Marks SingleBranchCases.ced6d5771dba5c9ca 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m32 : Marks SingleBranchCases.c6ced594553ecb3d9 2 true :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m33 : Marks SingleBranchCases.c6ced594553ecb3d9 6 true :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m34 : Marks SingleBranchCases.c2145639a844fd97b 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m35 : Marks SingleBranchCases.c2145639a844fd97b 6 false :=
  ⟨([7, 8, 9]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m36 : Marks SingleBranchCases.c859c51c0fc0ba3c5 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m37 : Marks SingleBranchCases.c01fd8ededcf384ec 3 true :=
  ⟨([4, 5, 6]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m38 : Marks SingleBranchCases.c4ad45b036838b27d 3 true :=
  ⟨([4, 5, 6]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m39 : Marks SingleBranchCases.cf9bb9c57d77f7e2c 3 true :=
  ⟨([4, 5, 6]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m40 : Marks SingleBranchCases.c6ec3a52f9a33f53b 3 true :=
  ⟨([4, 5, 6]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m41 : Marks SingleBranchCases.cc7a04426b8712f82 3 true :=
  ⟨([4, 5, 6]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m42 : Marks SingleBranchCases.cd2e8a4437a3ac5c9 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m43 : Marks SingleBranchCases.c7af033b912791a92 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m44 : Marks SingleBranchCases.cbffe651c65305c80 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m45 : Marks SingleBranchCases.c7020a41d88e61879 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m46 : Marks SingleBranchCases.c463611812f963506 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m47 : Marks SingleBranchCases.c1db5260a2eb2f324 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m48 : Marks SingleBranchCases.c15908ae6848d2539 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m49 : Marks SingleBranchCases.c9e7ee66bff672d8e 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m50 : Marks SingleBranchCases.c48fcb5cbdbc8db48 10 true :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m51 : Marks SingleBranchCases.cc0d9b25723626873 10 false :=
  ⟨([11, 12, 13]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m52 : Marks SingleBranchCases.ca1e80512c196b767 7 true :=
  ⟨([8, 9, 10]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m53 : Marks SingleBranchCases.c563b7ff8e4b5d719 11 false :=
  ⟨([12, 13, 14]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m54 : Marks SingleBranchCases.c0e106581d1ad2901 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m55 : Marks SingleBranchCases.cc6c7b748e81f161b 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m56 : Marks SingleBranchCases.cdeecfdf696e40ff3 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m57 : Marks SingleBranchCases.c571468d4bae938cb 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m58 : Marks SingleBranchCases.c9c8008e588f0271f 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m59 : Marks SingleBranchCases.c33015439cdc035d6 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m60 : Marks SingleBranchCases.c4f2e55b7a784c25f 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m61 : Marks SingleBranchCases.c25aba550ec47c7db 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m62 : Marks SingleBranchCases.ceb3c105be85a9db3 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m63 : Marks SingleBranchCases.c40d7dbe591b672a4 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m64 : Marks SingleBranchCases.c8f2283c0d172506b 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m65 : Marks SingleBranchCases.cc5ed544616ec76d3 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m66 : Marks SingleBranchCases.c2b30ac6118967297 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m67 : Marks SingleBranchCases.cf15e88f92b5519f3 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m68 : Marks SingleBranchCases.c9471b4461b66227a 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m69 : Marks SingleBranchCases.c1a16266e588232f2 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m70 : Marks SingleBranchCases.c9aaa046131571038 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m71 : Marks SingleBranchCases.ce2e9ddfbe6033a42 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m72 : Marks SingleBranchCases.cb45fed082edb3814 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m73 : Marks SingleBranchCases.ce7f9193f32498573 8 false :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m74 : Marks SingleBranchCases.cc6933bec8b3b22f9 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m75 : Marks SingleBranchCases.ce016328bf1139947 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m76 : Marks SingleBranchCases.c8bd97ce71bbd70ab 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m77 : Marks SingleBranchCases.c5770d85371a43c8d 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m78 : Marks SingleBranchCases.ccf619e0cc81a99f6 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m79 : Marks SingleBranchCases.c16fb9ab4540feee8 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m80 : Marks SingleBranchCases.cda7861a5bd2799e2 8 false :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m81 : Marks SingleBranchCases.cda7861a5bd2799e2 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m82 : Marks SingleBranchCases.c6d05ee82252188c6 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m83 : Marks SingleBranchCases.c4a4f83caaf5b1981 8 false :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m84 : Marks SingleBranchCases.c4a4f83caaf5b1981 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m85 : Marks SingleBranchCases.c517a599fdc8655bc 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m86 : Marks SingleBranchCases.c68d329514013e093 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m87 : Marks SingleBranchCases.ce8be5f7fffb06ba2 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m88 : Marks SingleBranchCases.c9b9657bd11d4544a 5 true :=
  ⟨([6, 7, 8]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m89 : Marks SingleBranchCases.c9b9657bd11d4544a 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m90 : Marks SingleBranchCases.c45ed9493ae589c13 5 true :=
  ⟨([6, 7, 8]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m91 : Marks SingleBranchCases.c45ed9493ae589c13 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m92 : Marks SingleBranchCases.c57235b4da823321c 1 true :=
  ⟨([2, 3, 4]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m93 : Marks SingleBranchCases.c57235b4da823321c 5 true :=
  ⟨([6, 7, 8]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m94 : Marks SingleBranchCases.c57235b4da823321c 9 true :=
  ⟨([10, 11, 12]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m95 : Marks SingleBranchCases.cad1b2706365cedde 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m96 : Marks SingleBranchCases.ccddf7a3a4c535941 7 true :=
  ⟨([8, 9, 10]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m97 : Marks SingleBranchCases.c056098cd0ff0f048 3 true :=
  ⟨([4, 5, 6]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m98 : Marks SingleBranchCases.c056098cd0ff0f048 7 true :=
  ⟨([8, 9, 10]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m99 : Marks SingleBranchCases.cdd45e568a6628890 7 true :=
  ⟨([8, 9, 10]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m100 : Marks SingleBranchCases.c5b05524c1d26c663 7 true :=
  ⟨([8, 9, 10]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m101 : Marks SingleBranchCases.c5b05524c1d26c663 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m102 : Marks SingleBranchCases.c02053c488708e79f 12 false :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m103 : Marks SingleBranchCases.c4f158a2218526207 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m104 : Marks SingleBranchCases.c353dd986b1952a4e 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m105 : Marks SingleBranchCases.c56a6e71f0eecb950 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m106 : Marks SingleBranchCases.cb61b00cc9eb67493 2 false :=
  ⟨([3, 4, 5]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m107 : Marks SingleBranchCases.cb61b00cc9eb67493 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m108 : Marks SingleBranchCases.cb0d6459fdaad2512 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m109 : Marks SingleBranchCases.c002d60b1115d3a06 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m110 : Marks SingleBranchCases.cd969ad7c89f13183 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m111 : Marks SingleBranchCases.cd969ad7c89f13183 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m112 : Marks SingleBranchCases.c41a1000158cb117f 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m113 : Marks SingleBranchCases.cd13cf47032ea45a0 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m114 : Marks SingleBranchCases.cd13cf47032ea45a0 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m115 : Marks SingleBranchCases.c1544a59d58b56272 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m116 : Marks SingleBranchCases.c23db4e21bb41200c 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m117 : Marks SingleBranchCases.c23db4e21bb41200c 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m118 : Marks SingleBranchCases.c6a1b9a36ef085ae1 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m119 : Marks SingleBranchCases.c6c6fa84e83e4328a 8 true :=
  ⟨([9, 10, 11]).get,by decide,by decide,by decide,by decide⟩

noncomputable def m120 : Marks SingleBranchCases.c6c6fa84e83e4328a 12 true :=
  ⟨([13, 14, 15]).get,by decide,by decide,by decide,by decide⟩

end SumnerLocal.ThreeArmBounds.Pivot.TwinLeaves

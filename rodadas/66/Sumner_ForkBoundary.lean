import Sumner_ForkGroup00
import Sumner_ForkGroup01
import Sumner_ForkGroup02
import Sumner_ForkGroup03
import Sumner_ForkGroup04
import Sumner_ForkGroup05
import Sumner_ForkGroup06
import Sumner_ForkGroup07
import Sumner_ForkGroup08
import Sumner_ForkGroup09
import Sumner_ForkGroup10
import Sumner_ForkGroup11
import Sumner_ForkGroup12
import Sumner_ForkGroup13
import Sumner_ForkGroup14
import Sumner_ForkGroup15
import Sumner_ForkGroup16
import Sumner_ForkGroup17

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundary (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree i q s)
      (ForkSites.site i).site.p (ForkSites.site i).site.outgoing 0 t) (30+2*t) := by
  intro V _ R ht room
  obtain ⟨j,hj⟩ := i
  match j with
  | 0 => exact full0 q s t R ht room
  | 1 => exact full1 q s t R ht room
  | 2 => exact full2 q s t R ht room
  | 3 => exact full3 q s t R ht room
  | 4 => exact full4 q s t R ht room
  | 5 => exact full5 q s t R ht room
  | 6 => exact full6 q s t R ht room
  | 7 => exact full7 q s t R ht room
  | 8 => exact full8 q s t R ht room
  | 9 => exact full9 q s t R ht room
  | 10 => exact full10 q s t R ht room
  | 11 => exact full11 q s t R ht room
  | 12 => exact full12 q s t R ht room
  | 13 => exact full13 q s t R ht room
  | 14 => exact full14 q s t R ht room
  | 15 => exact full15 q s t R ht room
  | 16 => exact full16 q s t R ht room
  | 17 => exact full17 q s t R ht room
  | 18 => exact full18 q s t R ht room
  | 19 => exact full19 q s t R ht room
  | 20 => exact full20 q s t R ht room
  | 21 => exact full21 q s t R ht room
  | 22 => exact full22 q s t R ht room
  | 23 => exact full23 q s t R ht room
  | 24 => exact full24 q s t R ht room
  | 25 => exact full25 q s t R ht room
  | 26 => exact full26 q s t R ht room
  | 27 => exact full27 q s t R ht room
  | 28 => exact full28 q s t R ht room
  | 29 => exact full29 q s t R ht room
  | 30 => exact full30 q s t R ht room
  | 31 => exact full31 q s t R ht room
  | 32 => exact full32 q s t R ht room
  | 33 => exact full33 q s t R ht room
  | 34 => exact full34 q s t R ht room
  | 35 => exact full35 q s t R ht room
  | 36 => exact full36 q s t R ht room
  | 37 => exact full37 q s t R ht room
  | 38 => exact full38 q s t R ht room
  | 39 => exact full39 q s t R ht room
  | 40 => exact full40 q s t R ht room
  | 41 => exact full41 q s t R ht room
  | 42 => exact full42 q s t R ht room
  | 43 => exact full43 q s t R ht room
  | 44 => exact full44 q s t R ht room
  | 45 => exact full45 q s t R ht room
  | 46 => exact full46 q s t R ht room
  | 47 => exact full47 q s t R ht room
  | 48 => exact full48 q s t R ht room
  | 49 => exact full49 q s t R ht room
  | 50 => exact full50 q s t R ht room
  | 51 => exact full51 q s t R ht room
  | 52 => exact full52 q s t R ht room
  | 53 => exact full53 q s t R ht room
  | 54 => exact full54 q s t R ht room
  | 55 => exact full55 q s t R ht room
  | 56 => exact full56 q s t R ht room
  | 57 => exact full57 q s t R ht room
  | 58 => exact full58 q s t R ht room
  | 59 => exact full59 q s t R ht room
  | 60 => exact full60 q s t R ht room
  | 61 => exact full61 q s t R ht room
  | 62 => exact full62 q s t R ht room
  | 63 => exact full63 q s t R ht room
  | 64 => exact full64 q s t R ht room
  | 65 => exact full65 q s t R ht room
  | 66 => exact full66 q s t R ht room
  | 67 => exact full67 q s t R ht room
  | 68 => exact full68 q s t R ht room
  | 69 => exact full69 q s t R ht room
  | 70 => exact full70 q s t R ht room
  | 71 => exact full71 q s t R ht room
  | 72 => exact full72 q s t R ht room
  | 73 => exact full73 q s t R ht room
  | 74 => exact full74 q s t R ht room
  | 75 => exact full75 q s t R ht room
  | 76 => exact full76 q s t R ht room
  | 77 => exact full77 q s t R ht room
  | 78 => exact full78 q s t R ht room
  | 79 => exact full79 q s t R ht room
  | 80 => exact full80 q s t R ht room
  | 81 => exact full81 q s t R ht room
  | 82 => exact full82 q s t R ht room
  | 83 => exact full83 q s t R ht room
  | 84 => exact full84 q s t R ht room
  | 85 => exact full85 q s t R ht room
  | 86 => exact full86 q s t R ht room
  | 87 => exact full87 q s t R ht room
  | 88 => exact full88 q s t R ht room
  | 89 => exact full89 q s t R ht room
  | 90 => exact full90 q s t R ht room
  | 91 => exact full91 q s t R ht room
  | 92 => exact full92 q s t R ht room
  | 93 => exact full93 q s t R ht room
  | 94 => exact full94 q s t R ht room
  | 95 => exact full95 q s t R ht room
  | 96 => exact full96 q s t R ht room
  | 97 => exact full97 q s t R ht room
  | 98 => exact full98 q s t R ht room
  | 99 => exact full99 q s t R ht room
  | 100 => exact full100 q s t R ht room
  | 101 => exact full101 q s t R ht room
  | 102 => exact full102 q s t R ht room
  | 103 => exact full103 q s t R ht room
  | 104 => exact full104 q s t R ht room
  | 105 => exact full105 q s t R ht room
  | 106 => exact full106 q s t R ht room
  | 107 => exact full107 q s t R ht room
  | 108 => exact full108 q s t R ht room
  | 109 => exact full109 q s t R ht room
  | 110 => exact full110 q s t R ht room
  | 111 => exact full111 q s t R ht room
  | 112 => exact full112 q s t R ht room
  | 113 => exact full113 q s t R ht room
  | 114 => exact full114 q s t R ht room
  | 115 => exact full115 q s t R ht room
  | 116 => exact full116 q s t R ht room
  | 117 => exact full117 q s t R ht room
  | 118 => exact full118 q s t R ht room
  | 119 => exact full119 q s t R ht room
  | 120 => exact full120 q s t R ht room
  | j+121 => omega

theorem all_counts (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (r t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree i q s)
      (ForkSites.site i).site.p (ForkSites.site i).site.outgoing r t) (30+2*r+2*t) := by
  intro V _ R ht room
  cases r with
  | zero => exact boundary i q s t R ht (by omega)
  | succ r => exact ForkSites.ordinary i q s r t R ht room

end SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary

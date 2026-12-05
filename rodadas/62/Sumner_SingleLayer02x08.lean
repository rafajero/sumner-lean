import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c5737def88ab4365f : Rule (edge cd2e9b6fb3d092c68) :=
  labelled_rule cd2e9b6fb3d092c68 c23c160a343dda29e cae44a7f27cdab4cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

def cb0fbb55fd03c7b8f : Rule (edge cd2e9b6fb3d092c68) :=
  labelled_rule cd2e9b6fb3d092c68 c7517c4eb6b9365ab c39922b1b82fd3bdd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @c33502228f278a7e3) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c2f2e9eb9338c1fa2 : Rule (edge c6352d36c6740ae6b) :=
  labelled_rule c6352d36c6740ae6b cab09b8411fb99fe2 cbb020daf01315505 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @c30a81c0e10b8ef08) (by exact @c437c99f72ec7b96f) (by decide) (by decide)

theorem s82cap (r t : ℕ) : s82cost r t≤0 := by
  have core : s82coreCost t≤0 := by unfold s82coreCost; omega
  by_cases enough : 4≤r+2*t+0
  · have fallback : max (s82coreCost t) (4-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s82cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

def c494c6f3c9789dddf : Rule (edge c5c37465d5e313b1d) :=
  labelled_rule c5c37465d5e313b1d c29c0fc0179659de3 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @c5da1d496950dc23e) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cc7d408458272687d : Rule (edge cc5f3b7d1a4ea44a3) :=
  labelled_rule cc5f3b7d1a4ea44a3 cce9e6d6b97e3d710 ce9a9fe1773e586bb ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4]).get
    6 8 (by exact @c10b1b0a4fdb22f29) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def c84ed06e0ce45d623 : Rule (edge c5c37465d5e313b1d) :=
  labelled_rule c5c37465d5e313b1d c0dc3fb5b27d5451c ce9a9fe1773e586bb ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 8 (by exact @c39f0592887931b73) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

theorem c84464f003817a30b : Universal (edge c5c2e604e1bdeb4d0) 24 := by
  intro V _ R ht size
  exact c5a05fcc954896896.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c846f926b01ecf32c : Universal (edge cc26a78ad84def58f) 26 := by
  intro V _ R ht size
  exact c58ba32395a700b42.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c2b61520fcdc5c5d9 : Universal (edge c185c5b9627047de6) 28 := by
  intro V _ R ht size
  exact c5bed1ffdeff76f70.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cbc239e0f0e6430db : Universal (edge cb53cffc34e167650) 30 := by
  intro V _ R ht size
  exact c5aa32bb4bf4aca13.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c8cf654ae2ec38f24 : Universal (edge c6a577295c16666f4) 32 := by
  intro V _ R ht size
  exact c17ae9b3fe9642423.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ca1a4b0b3da34c5a5 : Universal (edge c5ce0a99813ba8fe5) 34 := by
  intro V _ R ht size
  exact ce82468cf6e6b7670.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cf7d970eba1b3e63d : Universal (edge c27984160dd5f37ec) 36 := by
  intro V _ R ht size
  exact c36f2cfe7848d4514.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def c788efc8ae1e23c95 : Rule (edge c6bb08b99ebfcf4cf) :=
  labelled_rule c6bb08b99ebfcf4cf c39922b1b82fd3bdd c5daeac4089fd81ee ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 12 (by exact @c066a270a282d42d0) (by exact @cf78efd0c486059aa) (by decide) (by decide)

def c9ba6c7cfbaca26c9 : Rule (edge c91b93806298862cf) :=
  labelled_rule c91b93806298862cf c39922b1b82fd3bdd cc2c7d9966935c922 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @ca05060e7d26ee74b) (by decide) (by decide)

def c761ec965ef90ae4e : Rule (edge c8663da26e4bb7600) :=
  labelled_rule c8663da26e4bb7600 c39922b1b82fd3bdd cb0e7f9356d7c98d0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c70d6364228014dba) (by decide) (by decide)

def cdd19507059bec2f1 : Rule (edge c5459bbb4b33b7788) :=
  labelled_rule c5459bbb4b33b7788 c99f6924414232da2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @cf48ffc352d2dee45) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c527acfb5f72adcb3 : Rule (edge c5459bbb4b33b7788) :=
  labelled_rule c5459bbb4b33b7788 c08759f282c1dbacb c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    5 3 (by exact @c669a38dd1c50710c) (by exact @c23283b870e88006f) (by decide) (by decide)

def cf0c25368f504ed60 : Rule (edge cf41aeb1f146e7fa0) :=
  labelled_rule cf41aeb1f146e7fa0 ca62d18ca48b3dfa8 cb0e7f9356d7c98d0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 8 (by exact @c0438b30a0b68fe7b) (by exact @c70d6364228014dba) (by decide) (by decide)

def c3f87947aaa6b6d0d : Rule (edge c77d41f9b33101ba5) :=
  labelled_rule c77d41f9b33101ba5 ca62d18ca48b3dfa8 ce2cf8ccfe7830c1a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @c0438b30a0b68fe7b) (by exact @c41c728c5cac2c9ea) (by decide) (by decide)

def ce22988115a812c7e : Rule (edge c1961079bacf5ec7f) :=
  labelled_rule c1961079bacf5ec7f ccc1c5c3c4f71e44e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @c6bc2b9de2c93835e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c550782d0a01b6703 : Rule (edge c1961079bacf5ec7f) :=
  labelled_rule c1961079bacf5ec7f c147beb9bb9d8fad7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 3 (by exact @c2e762c9b13208d3d) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc57599f7c8720794 : Rule (edge cd2b5b60da6b1bfcc) :=
  labelled_rule cd2b5b60da6b1bfcc c0345d5e6034a0fd3 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5]).get
    6 3 (by exact @ce34f4360bdf75824) (by exact @c23283b870e88006f) (by decide) (by decide)

def c93f85b6883692e11 : Rule (edge cb2318e47fec31bf5) :=
  labelled_rule cb2318e47fec31bf5 c39922b1b82fd3bdd cba87f8a1fc62bbfc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @cd9997b353834b01a) (by decide) (by decide)

def cf59896ed753c4940 : Rule (edge c74ab1bf14be231ad) :=
  labelled_rule c74ab1bf14be231ad c39922b1b82fd3bdd cec1359e39048f509 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @cb8fff46f7486317f) (by decide) (by decide)

def c4ef8ab1e02a5abd8 : Rule (edge cb5988f9443bbe1c5) :=
  labelled_rule cb5988f9443bbe1c5 c39922b1b82fd3bdd c13a5d9e4fd7078ac ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @c4290e4d02ebf907d) (by decide) (by decide)

theorem ccf6f5ee79400b7a5 : Universal (edge c99fa51707ff99e79) 11 :=
  combine_pieces c99fa51707ff99e79 c04eae945e7341ca4 c3f6352820471d48b ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @ce139e66214446db1) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

def ca1b0e337182ecc36 : Rule (edge c0a4d70643ea5905f) :=
  labelled_rule c0a4d70643ea5905f c39922b1b82fd3bdd c81425fbea29841c8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @cfb9851b0abb871e2) (by decide) (by decide)

def c37f78c0cdc3d1a64 : Rule (edge cde3d68767b84b76b) :=
  labelled_rule cde3d68767b84b76b c333a878e83ea8d96 c08759f282c1dbacb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c669a38dd1c50710c) (by decide) (by decide)

def c009f24c7185a3345 : Rule (edge cde3d68767b84b76b) :=
  labelled_rule cde3d68767b84b76b cf6e31052a120d75e cbcdbc32905eeba56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @c7a9b827b73cf5980) (by exact @c9ead967d090b4657) (by decide) (by decide)

def cf5031af84e1d81b1 : Rule (edge cde3d68767b84b76b) :=
  labelled_rule cde3d68767b84b76b c39922b1b82fd3bdd cc7fecc34dec86e67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @c066a270a282d42d0) (by exact @c57cd45e897afaf52) (by decide) (by decide)

def c9017a52ccbc81880 : Rule (edge c6ac5cea186b9644f) :=
  labelled_rule c6ac5cea186b9644f c39922b1b82fd3bdd c706dacb6dcbc2327 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c5e2b6e45808c67ed) (by decide) (by decide)

def c00bda256d4928c89 : Rule (edge c6ac5cea186b9644f) :=
  labelled_rule c6ac5cea186b9644f ce626dbab01b6386f c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3)]).get
    10 4 (by exact @cfc391206943aea8b) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cec20318a0072f5c0 : Universal (edge cd354394b1db4d05e) 16 :=
  combine_pieces cd354394b1db4d05e c21d6b4b6e2e72874 c9b864fd615b544d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 10 (by exact @c96a43e456a0e89a4) (by exact @cf85807a9c359c955) (by decide) (by decide)

theorem c22467a2d5fa0a20f : Universal (edge c2befeb6a884f5e39) 14 :=
  combine_pieces c2befeb6a884f5e39 c21d6b4b6e2e72874 cbcdbc32905eeba56 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c96a43e456a0e89a4) (by exact @c9ead967d090b4657) (by decide) (by decide)

theorem c4b0cb0c63f54ed42 : Universal (edge c124480314fdc1e74) 12 :=
  combine_pieces c124480314fdc1e74 c21d6b4b6e2e72874 c780957433c58d711 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 6 (by exact @c96a43e456a0e89a4) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

theorem cced6fd2b8e876407 : Universal (edge c13436b2e0b85b8e5) 10 :=
  combine_pieces c13436b2e0b85b8e5 c21d6b4b6e2e72874 cc7fecc34dec86e67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @c96a43e456a0e89a4) (by exact @c57cd45e897afaf52) (by decide) (by decide)

theorem ce9318cd85b984447 : Universal (edge c89b7674f44732a3f) 12 :=
  combine_pieces c89b7674f44732a3f c34c77c07615c167f c3f6352820471d48b ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 5 (by exact @c447d511931adee0e) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

def c5edc614fbc0c1985 : Rule (edge cc982dcc94861b84f) :=
  labelled_rule cc982dcc94861b84f ce626dbab01b6386f c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4)]).get
    10 5 (by exact @cfc391206943aea8b) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c03b1d1901b53564c : Rule (edge c3c3ae30fb5e05115) :=
  labelled_rule c3c3ae30fb5e05115 ca62d18ca48b3dfa8 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @c0438b30a0b68fe7b) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c56a163bcf66d50a8 : Rule (edge c1616fb77f5ed3e7b) :=
  labelled_rule c1616fb77f5ed3e7b c39922b1b82fd3bdd c47b123dab269f91c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c11837a728005c3b2) (by decide) (by decide)

def c6a2fe8c05910e732 : Rule (edge c8bf289b06060f3b0) :=
  labelled_rule c8bf289b06060f3b0 c39922b1b82fd3bdd c775fde462fef990b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 10)]).get
    6 13 (by exact @c066a270a282d42d0) (by exact @ce215103f0d4d36a8) (by decide) (by decide)

def c591fa7353507e8ee : Rule (edge c46ba0d553c82d629) :=
  labelled_rule c46ba0d553c82d629 c39922b1b82fd3bdd c32f4c0b5199b0679 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9)]).get
    6 11 (by exact @c066a270a282d42d0) (by exact @cee0ca1973c1e7dca) (by decide) (by decide)

def c2b0aa7c3211d3c0e : Rule (edge cae5452d5cd94775e) :=
  labelled_rule cae5452d5cd94775e c39922b1b82fd3bdd c5dae421eaf3b478d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @cc053756b97b1a85b) (by decide) (by decide)

def cd3250cb4342b5d5a : Rule (edge c8063bc531bad3d79) :=
  labelled_rule c8063bc531bad3d79 c39922b1b82fd3bdd cadb4510d8b66d46a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c5469954f58b6c5c1) (by decide) (by decide)

def c29a3fb751218ad4d : Rule (edge ca370b3a1245b30b9) :=
  labelled_rule ca370b3a1245b30b9 ce987a30f7a1627b5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c46cd48831e1680e9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2e4bdcb10e8bd08c : Rule (edge ca370b3a1245b30b9) :=
  labelled_rule ca370b3a1245b30b9 c9b6a1b49c1629df0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5]).get
    6 3 (by exact @cc90c4c6322bc7026) (by exact @c23283b870e88006f) (by decide) (by decide)

def c4f0a1c1d884c4e12 : Rule (edge c763f06495293ef3c) :=
  labelled_rule c763f06495293ef3c c39922b1b82fd3bdd c729482c3ff892f6c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 16 (by exact @c066a270a282d42d0) (by exact @c0486646b884ede90) (by decide) (by decide)

theorem ceeb761fe717f695e : Universal (edge c09c8161f3d7852bd) 14 :=
  combine_pieces c09c8161f3d7852bd cb369f3a5b060e1a2 cbcdbc32905eeba56 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @c4728d7666d542efb) (by exact @c9ead967d090b4657) (by decide) (by decide)

theorem c092ef39dc485508e : Universal (edge c4f903188d0411a7b) 12 :=
  combine_pieces c4f903188d0411a7b cb369f3a5b060e1a2 c780957433c58d711 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @c4728d7666d542efb) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

def cad19661d21dfd00b : Rule (edge c2732ee2ddbb536d9) :=
  labelled_rule c2732ee2ddbb536d9 c39922b1b82fd3bdd cfef31d6414493502 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7)]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c2b6a5ffee43bc0b1) (by decide) (by decide)

def cae81c357817c66b8 : Rule (edge cf85ac768a96b4fbf) :=
  labelled_rule cf85ac768a96b4fbf c39922b1b82fd3bdd c960b37a2c10805e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c5def3ae868d4c506) (by decide) (by decide)

theorem s83cap (r t : ℕ) : s83cost r t≤1 := by
  have core : s83coreCost t≤0 := by unfold s83coreCost; omega
  by_cases enough : 4≤r+2*t+1
  · have fallback : max (s83coreCost t) (4-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s83cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

def c4d2a6038092847db : Rule (edge c623e142232f066d9) :=
  labelled_rule c623e142232f066d9 c4038fb9b25c265fd c9b2ff02428da58ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c4ab3b615f1312168) (by decide) (by decide)

def c1b79c015e0edfb40 : Rule (edge c623e142232f066d9) :=
  labelled_rule c623e142232f066d9 c7f26bb9220e70106 c346205c5638df694 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c53a20569d2f022da) (by decide) (by decide)

def cad2f9949f3d45706 : Rule (edge c05d966740b369979) :=
  labelled_rule c05d966740b369979 c4038fb9b25c265fd c235ddb5fda4db6e5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c96391770de80fb56) (by decide) (by decide)

def c6c899bd8c05d5a5f : Rule (edge c69b52304f0cff345) :=
  labelled_rule c69b52304f0cff345 c7f26bb9220e70106 c5daeac4089fd81ee ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @cf78efd0c486059aa) (by decide) (by decide)

def c415c5fc49d554895 : Rule (edge cf3c36bb66a1d201a) :=
  labelled_rule cf3c36bb66a1d201a c7f26bb9220e70106 cc2c7d9966935c922 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @ca05060e7d26ee74b) (by decide) (by decide)

def c0704219861470bf8 : Rule (edge c82bd91087f495efc) :=
  labelled_rule c82bd91087f495efc c7f26bb9220e70106 cb0e7f9356d7c98d0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c70d6364228014dba) (by decide) (by decide)

theorem s84cap (r t : ℕ) : s84cost r t≤0 := by
  have core : s84coreCost t≤0 := by unfold s84coreCost; omega
  by_cases enough : 3≤r+2*t+0
  · have fallback : max (s84coreCost t) (3-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s84cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def c52204fa1ac4af019 : Rule (edge c4bbd57626deef569) :=
  labelled_rule c4bbd57626deef569 c7f26bb9220e70106 c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c63bb612f572e4f24 : Rule (edge c4bbd57626deef569) :=
  labelled_rule c4bbd57626deef569 c4038fb9b25c265fd c7418b8638e50187b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @cbb14a10011d92a8e) (by decide) (by decide)

theorem c2971c6f8a1688868 : Universal (edge c6963e48a245fb5f0) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c6963e48a245fb5f0) 24 _ R ht size
  intro U _ R ht size
  exact c18aba984de67931d.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c01bf9ee75ae9dd53 : Universal (edge c871bba69dfb8c2fc) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c871bba69dfb8c2fc) 26 _ R ht size
  intro U _ R ht size
  exact cf552f37fe8fc17f0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def c303db74aa71a4170 : Rule (edge c13a3698f31706f71) :=
  labelled_rule c13a3698f31706f71 c39922b1b82fd3bdd cd5e3a2d7d1e22c18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @c066a270a282d42d0) (by exact @c1ae442e77287909e) (by decide) (by decide)

def cba6b2eb979d1c7ef : Rule (edge c3ad8e16b749a1a22) :=
  labelled_rule c3ad8e16b749a1a22 c39922b1b82fd3bdd cc9dc57262c63ba76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c98d4bdf4b0f6ca03) (by decide) (by decide)

def cf6429b3af786df07 : Rule (edge c20f072de787c2294) :=
  labelled_rule c20f072de787c2294 c39922b1b82fd3bdd cf2d76d73a83d5267 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @c1400d8c64c5301c9) (by decide) (by decide)

def c15d40f06000d1cd3 : Rule (edge cacd5d44d386cd7a0) :=
  labelled_rule cacd5d44d386cd7a0 c39922b1b82fd3bdd c1708dcde7368a0ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 4 (by exact @c066a270a282d42d0) (by exact @ccbea9087631b00c0) (by decide) (by decide)

def ce2e7bc5a1dc5c3ae : Rule (edge cacd5d44d386cd7a0) :=
  labelled_rule cacd5d44d386cd7a0 c333a878e83ea8d96 ce89d25a94bf5bcc7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cae22c2ba68a9242e) (by decide) (by decide)

def cdc55f538e0160729 : Rule (edge c1634fa3d558165f3) :=
  labelled_rule c1634fa3d558165f3 c7f26bb9220e70106 cd5e3a2d7d1e22c18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @c1ae442e77287909e) (by decide) (by decide)

theorem s85cap (r t : ℕ) : s85cost r t≤0 := by
  have core : s85coreCost t≤0 := by unfold s85coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s85coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s85cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

noncomputable def caacff35b6c5eb5b5 : PortOrder.Rule (edge c2c22269a4799bb61) :=
  PortOrder.labelled c2c22269a4799bb61 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c039875d8305e851a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c039875d8305e851a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf9fb3f5633b99fac) (by exact @c7227043c9b76d235))
    c3ddd9d3b68e8d543 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2c22269a4799bb61.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c039875d8305e851a c506505ea77394bb5) p)) (c3ddd9d3b68e8d543 e.1) (c3ddd9d3b68e8d543 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s86cap (r t : ℕ) : s86cost r t≤0 := by
  have core : s86coreCost t≤0 := by unfold s86coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s86coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s86cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem cab3e033fdd0668f1 : PortOrder.Middle (edge c900540ee18b610ad) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c900540ee18b610ad) c0903213e508d9965 21 8 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c900540ee18b610ad) (edge c4781a4657d72e7b6) c0903213e508d9965 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s87cap (r t : ℕ) : s87cost r t≤0 := by
  have core : s87coreCost t≤0 := by unfold s87coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s87coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s87cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c5c22160f8d003c4b : PortOrder.Middle (edge cfe9db49bf4010e2e) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfe9db49bf4010e2e) c2fd379789e3af6f1 20 8 11 {5}
    [(0,5,false,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,false,0), (11,9,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfe9db49bf4010e2e) (edge c4781a4657d72e7b6) c2fd379789e3af6f1 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s88cap (r t : ℕ) : s88cost r t≤0 := by
  have core : s88coreCost t≤0 := by unfold s88coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s88coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s88cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s89cap (r t : ℕ) : s89cost r t≤0 := by
  have core : s89coreCost t≤0 := by unfold s89coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s89coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s89cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem c9ba3cbad10e987ee : PortOrder.Middle (edge cf834e3dc536f8b42) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf834e3dc536f8b42) c2fd379789e3af6f1 20 9 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (10,9,true,0), (11,9,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf834e3dc536f8b42) (edge c4781a4657d72e7b6) c2fd379789e3af6f1 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c199da887df5baecb : Universal (edge cd8b2cf1801e85e7e) 11 :=
  combine_pieces cd8b2cf1801e85e7e c8436cd5ab7e67588 c333a878e83ea8d96 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @cd9a257c447c0be80) (by exact @c23283b870e88006f) (by decide) (by decide)

noncomputable def c3e103521f65ab994 : PortOrder.Rule (edge c533b5ce9952811fa) :=
  PortOrder.labelled c533b5ce9952811fa (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c703d2ef855a6461f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c703d2ef855a6461f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0be589a98ff180e4) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c533b5ce9952811fa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c703d2ef855a6461f c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s90cap (r t : ℕ) : s90cost r t≤0 := by
  have core : s90coreCost t≤0 := by unfold s90coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s90coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s90cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s91cap (r t : ℕ) : s91cost r t≤0 := by
  have core : s91coreCost t≤0 := by unfold s91coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s91coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s91cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem cfdb3c6a699b87b9b : PortOrder.Middle (edge c0f6b5e30c10b3ad5) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0f6b5e30c10b3ad5) c1157203545d1fcae 29 9 15 {1}
    [(0,1,false,0), (5,0,true,0), (9,0,true,0), (13,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (2,1,true,0), (14,13,false,0), (15,13,false,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0f6b5e30c10b3ad5) (edge c4781a4657d72e7b6) c1157203545d1fcae {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1c1c64e9b22a54df : PortOrder.Middle (edge c0328a5400fe474a0) 26 8 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0328a5400fe474a0) c0d3a03b0b3b358f5 26 8 14 {4}
    [(0,4,false,0), (1,0,true,0), (8,0,true,0), (12,0,true,0), (2,1,true,0), (3,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,12,false,0), (14,12,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0328a5400fe474a0) (edge c4781a4657d72e7b6) c0d3a03b0b3b358f5 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc6b7b4bce15a7cc2 : PortOrder.Middle (edge c862b4d1a81348573) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c862b4d1a81348573) c132dc13362f88822 20 9 11 {4}
    [(0,4,false,0), (5,4,true,0), (6,4,true,0), (1,0,true,0), (8,0,true,0), (2,1,true,0), (3,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c862b4d1a81348573) (edge c4781a4657d72e7b6) c132dc13362f88822 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3efa68c4d100b9e8 : Rule (edge c3ee4b267a2f89d9e) :=
  labelled_rule c3ee4b267a2f89d9e c333a878e83ea8d96 c8a75f6f167b7ab45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @ccd7b8f2d858ca805) (by decide) (by decide)

def cbd7da7c6740d4b1f : Rule (edge c010633d8516d801e) :=
  labelled_rule c010633d8516d801e c333a878e83ea8d96 c3dcd9d8a3997b537 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @cef15c49437f331d7) (by decide) (by decide)

def c26200cb27909bf7f : Rule (edge cf769509529c51722) :=
  labelled_rule cf769509529c51722 c333a878e83ea8d96 c9a676aa73f923719 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c9410e44c447ca132) (by decide) (by decide)

def cadafe7c5e96595bd : Rule (edge cf769509529c51722) :=
  labelled_rule cf769509529c51722 c4781a4657d72e7b6 c8a75f6f167b7ab45 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @ccd7b8f2d858ca805) (by decide) (by decide)

def cb5850ea354adb596 : Rule (edge c3ee4b267a2f89d9e) :=
  labelled_rule c3ee4b267a2f89d9e c318e866e782d32cc c5f5b94c6e2d557f1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @c50b7112508afef0b) (by decide) (by decide)

theorem c920112ee711541fe : PortOrder.Middle (edge c90c8a53acba11705) 18 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c90c8a53acba11705) cdda31ffb47b548a9 18 7 10 {4}
    [(0,4,false,0), (5,4,true,0), (1,0,true,0), (8,0,true,0), (2,1,true,0), (9,8,false,0), (10,8,false,0), (3,1,true,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c90c8a53acba11705) (edge c4781a4657d72e7b6) cdda31ffb47b548a9 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c1eac8d7af0ff8731 : Rule (edge ccc8f05f095bf158a) :=
  labelled_rule ccc8f05f095bf158a c506505ea77394bb5 c85b5959cb4b0478d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c1408257861494725) (by decide) (by decide)

theorem c90ba30943a7ab3cc : PortOrder.Middle (edge c200ae8d80b1a87c3) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c200ae8d80b1a87c3) cbad84cccc5ac7bbd 31 11 16 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (9,0,true,0), (13,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (14,13,false,0), (15,13,false,0), (4,1,true,0), (16,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c200ae8d80b1a87c3) (edge c4781a4657d72e7b6) cbad84cccc5ac7bbd {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c94b403731c88b51a : PortOrder.Middle (edge c843a0318e27f272d) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c843a0318e27f272d) c5ecc2a87a58c3d93 33 13 17 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,true,0), (9,0,true,0), (13,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (14,13,false,0), (15,13,false,0), (16,1,true,0), (17,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c843a0318e27f272d) (edge c4781a4657d72e7b6) c5ecc2a87a58c3d93 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccde27c9ea6648c4f : PortOrder.Middle (edge cafa7a8af693e07aa) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cafa7a8af693e07aa) cf985999be08c0504 35 15 18 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (16,1,true,0), (5,0,true,0), (9,0,true,0), (13,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (14,13,false,0), (15,13,false,0), (17,1,true,0), (18,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cafa7a8af693e07aa) (edge c4781a4657d72e7b6) cf985999be08c0504 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c46d1b430b92cc96d : PortOrder.Middle (edge c540d26012fb52da7) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c540d26012fb52da7) cbad84cccc5ac7bbd 31 11 16 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (5,0,true,0), (9,0,true,0), (13,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (14,13,false,0), (15,13,false,0), (4,1,true,0), (16,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c540d26012fb52da7) (edge c4781a4657d72e7b6) cbad84cccc5ac7bbd {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c92d9db9404301d59 : PortOrder.Middle (edge c968442cd5ff7f6c6) 28 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c968442cd5ff7f6c6) c33098f19822d0a09 28 9 15 {4}
    [(0,4,false,0), (5,4,true,0), (1,0,true,0), (8,0,true,0), (12,0,true,0), (2,1,true,0), (3,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,12,false,0), (14,12,false,0), (6,4,true,0), (15,1,false,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c968442cd5ff7f6c6) (edge c4781a4657d72e7b6) c33098f19822d0a09 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc16de30e221876fe : PortOrder.Middle (edge c4bac7df09c7c446f) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4bac7df09c7c446f) c8c14a293455a07cb 21 9 12 {1}
    [(0,1,false,0), (12,1,false,0), (4,0,true,0), (8,0,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (2,1,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4bac7df09c7c446f) (edge c4781a4657d72e7b6) c8c14a293455a07cb {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c567ee556e13fa8aa : Universal (edge cf1caf74df9894487) 13 :=
  combine_pieces cf1caf74df9894487 c39922b1b82fd3bdd c73a906e477b7c259 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @c066a270a282d42d0) (by exact @c6b6582bb8a2b2458) (by decide) (by decide)

def c041c08ef3fdbc11a : Rule (edge c34c653e42a60e923) :=
  labelled_rule c34c653e42a60e923 c333a878e83ea8d96 c25ceaa8fb88a1662 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cd0ada93ae29a63b3) (by decide) (by decide)

theorem c5a64873c9b77e2d8 : PortOrder.Middle (edge c7ebfed5d8fd24909) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7ebfed5d8fd24909) cf8893fdf69daad6d 18 8 9 {2}
    [(0,2,false,0), (3,2,true,0), (4,2,true,0), (1,0,true,0), (6,0,true,0), (10,1,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7ebfed5d8fd24909) (edge c4781a4657d72e7b6) cf8893fdf69daad6d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3a1b6958dc735a23 : Rule (edge c12c88b8ffc33607b) :=
  labelled_rule c12c88b8ffc33607b ce82213ce79caf717 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c7cd8a866a08c68cb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9f8f1937cef72658 : Rule (edge c12c88b8ffc33607b) :=
  labelled_rule c12c88b8ffc33607b c333a878e83ea8d96 cdcdf9acba074a3f5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c8103cfe653c6aa22) (by decide) (by decide)

theorem c49c9432e7272b23d : PortOrder.Middle (edge c80150c255c61bf43) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c80150c255c61bf43) c22aa716157c05d75 33 15 19 {13}
    [(0,13,true,0), (1,0,false,0), (5,0,false,0), (9,0,false,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (17,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,13,true,0), (15,13,true,0), (16,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c80150c255c61bf43) (edge c4781a4657d72e7b6) c22aa716157c05d75 {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c48c873ec80112ab1 : PortOrder.Middle (edge c3243a7926c66e5a9) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3243a7926c66e5a9) cb74c2251a3b17113 29 11 16 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (8,0,true,0), (12,0,true,0), (6,5,true,0), (7,5,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,12,false,0), (14,12,false,0), (3,1,true,0), (4,1,true,0), (16,1,true,0), (15,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3243a7926c66e5a9) (edge c4781a4657d72e7b6) cb74c2251a3b17113 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7d5c492322dde5a3 : PortOrder.Middle (edge cb496bfbe92940c81) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb496bfbe92940c81) c760a7b97c4a96464 35 16 19 {13}
    [(0,13,true,0), (14,13,true,0), (1,0,false,0), (5,0,false,0), (9,0,false,0), (2,1,false,0), (3,1,false,0), (4,1,false,0), (17,1,false,0), (18,1,false,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (15,13,true,0), (16,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb496bfbe92940c81) (edge c4781a4657d72e7b6) c760a7b97c4a96464 {13} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c02f9a10a62c97633 : PortOrder.Middle (edge c4ee0e418bf9ef70b) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4ee0e418bf9ef70b) c6a814d9e967bd88b 30 10 16 {4}
    [(0,4,false,0), (5,4,true,0), (6,4,true,0), (1,0,true,0), (8,0,true,0), (12,0,true,0), (2,1,true,0), (3,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,12,false,0), (14,12,false,0), (15,1,false,0), (16,1,false,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4ee0e418bf9ef70b) (edge c4781a4657d72e7b6) c6a814d9e967bd88b {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4397950dcdf74b23 : PortOrder.Middle (edge c61590e1b37da85af) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c61590e1b37da85af) cc2c293c95c600a01 28 8 15 {3}
    [(0,3,false,0), (4,3,true,0), (1,0,true,0), (7,0,true,0), (11,0,true,0), (2,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,1,false,0), (12,11,false,0), (13,11,false,0), (15,1,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c61590e1b37da85af) (edge c4781a4657d72e7b6) cc2c293c95c600a01 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c83d09cbb5be56266 : PortOrder.Middle (edge c5ce5ae9f91897ad4) 26 8 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5ce5ae9f91897ad4) cff6dfc1af00e942a 26 8 14 {2}
    [(0,2,false,0), (1,0,true,0), (6,0,true,0), (10,0,true,0), (13,1,false,0), (14,1,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,false,0), (12,10,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5ce5ae9f91897ad4) (edge c4781a4657d72e7b6) cff6dfc1af00e942a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s92cap (r t : ℕ) : s92cost r t≤1 := by
  have core : s92coreCost t≤0 := by unfold s92coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s92coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s92cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s93cap (r t : ℕ) : s93cost r t≤1 := by
  have core : s93coreCost t≤0 := by unfold s93coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s93coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s93cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s94cap (r t : ℕ) : s94cost r t≤1 := by
  have core : s94coreCost t≤0 := by unfold s94coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s94coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s94cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem c3c856e8d09d42c23 : Universal (edge c302f0b5829cd5575) 12 :=
  combine_pieces c302f0b5829cd5575 c3e2c7fa60d5aaeb4 c5f3a6e7123b3aa24 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c9b08c4bfd7b93897) (by decide) (by decide)

theorem c2c406244164e5db4 : Universal (edge c815f6a65d2393ef7) 9 :=
  combine_pieces c815f6a65d2393ef7 c3e2c7fa60d5aaeb4 c61c0e340bc2fa168 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4]).get
    6 5 (by exact @c446cc96bbc4b7064) (by exact @c702a2437bd6fe094) (by decide) (by decide)

theorem c2af4b64d9fd99651 : Universal (edge c7b9a91b3ed185f58) 12 :=
  combine_pieces c7b9a91b3ed185f58 ccd5fc972f10e9e6f c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @c6d00bc8e9f395056) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c888b00d60c71f848 : Universal (edge cbe26e3c7ff0d7d97) 13 :=
  combine_pieces cbe26e3c7ff0d7d97 c5c222a4a1bdc2cc5 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @cb3db5e66d76a9991) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c25516392c93f5b1e : PortOrder.Middle (edge c1c5ce25d967f5aef) 36 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1c5ce25d967f5aef) cab8b0231d563b825 36 16 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (1,12,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (8,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (17,0,true,0), (18,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1c5ce25d967f5aef) (edge c4781a4657d72e7b6) cab8b0231d563b825 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbc51d16ebbc2d342 : Universal (edge c4be51512abbf1a8f) 22 :=
  combine_pieces c4be51512abbf1a8f cccd066a6520e3343 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    22 6 (by exact @ca20811b7eaf2f95b) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cd36e813ca698e30f : Rule (edge c1c5ce25d967f5aef) :=
  labelled_rule c1c5ce25d967f5aef c66fe8c4eedcf99b7 cb0c07b33c59199a0 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @c05e2d8f6662d9e7a) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem c7d986e4133b4bf20 : PortOrder.Middle (edge cada29c9f4a10e73f) 38 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cada29c9f4a10e73f) cffdb1b77219d4b6d 38 17 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (1,12,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (8,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (18,0,true,0), (19,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cada29c9f4a10e73f) (edge c4781a4657d72e7b6) cffdb1b77219d4b6d {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce26429a28e8fbcd1 : Universal (edge c4733e2cf47bac1a5) 22 :=
  combine_pieces c4733e2cf47bac1a5 cccd066a6520e3343 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    22 7 (by exact @ca20811b7eaf2f95b) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c9651d8c41a634860 : Rule (edge cada29c9f4a10e73f) :=
  labelled_rule cada29c9f4a10e73f c7fad7dbefe3c57fe cb0c07b33c59199a0 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @c4e779bf0a02d3a83) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem cfe4aa17a8601c440 : Universal (edge c5d9e6eb5a323b364) 22 :=
  combine_pieces c5d9e6eb5a323b364 cccd066a6520e3343 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @ca20811b7eaf2f95b) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def cde8b9f8e9a0c4c08 : Rule (edge c30bd36c46dc25bc0) :=
  labelled_rule c30bd36c46dc25bc0 c2173d6f991883e70 cb0c07b33c59199a0 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem cdbb67f3b1d5d3007 : Universal (edge cc3e22fb1c6b05a0e) 22 :=
  combine_pieces cc3e22fb1c6b05a0e cccd066a6520e3343 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @ca20811b7eaf2f95b) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem c4cc74300badf4285 : PortOrder.Middle (edge cc71b92cc13b387ce) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc71b92cc13b387ce) c8d4aa22e0a24a807 29 12 16 {12}
    [(11,12,false,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (7,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc71b92cc13b387ce) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf5241ae4da463415 : Universal (edge c77616d54de8b7ab2) 17 :=
  combine_pieces c77616d54de8b7ab2 c767e3e2cfe3bc60c cbcdbc32905eeba56 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    16 8 (by exact @c28f1205d3b3c9e32) (by exact @c9ead967d090b4657) (by decide) (by decide)

theorem caa2afbffcd667180 : Universal (edge c3957741d8e164015) 17 :=
  combine_pieces c3957741d8e164015 ce626dbab01b6386f c4651e3709bb3fe98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 10 (by exact @cfc391206943aea8b) (by exact @c8796e3ddb13f0acb) (by decide) (by decide)

theorem c3360f00ad0275a3e : PortOrder.Middle (edge ccd8d7c0d4742492a) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccd8d7c0d4742492a) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (7,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccd8d7c0d4742492a) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cde8efcb56111cc1c : Universal (edge cd9d4c9168824cce7) 19 :=
  combine_pieces cd9d4c9168824cce7 c767e3e2cfe3bc60c c9b864fd615b544d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 10 (by exact @c28f1205d3b3c9e32) (by exact @cf85807a9c359c955) (by decide) (by decide)

theorem cb4063c8c379ef69d : PortOrder.Middle (edge c2cf004b205ba3db3) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2cf004b205ba3db3) cf6b3de6690796862 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (7,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2cf004b205ba3db3) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c102a60df1a376078 : Universal (edge c6e1a332bf9a11b06) 21 :=
  combine_pieces c6e1a332bf9a11b06 c767e3e2cfe3bc60c c754bb933599995cc ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 12 (by exact @c28f1205d3b3c9e32) (by exact @c6c42a963d26568b1) (by decide) (by decide)

def c904ee393149b8708 : Rule (edge cae7dd1ba0a3e4477) :=
  labelled_rule cae7dd1ba0a3e4477 c7517c4eb6b9365ab cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 20 (by exact @c33502228f278a7e3) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem cd2c714c422086a48 : PortOrder.Middle (edge c8015c4c2b756811b) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8015c4c2b756811b) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (7,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (16,12,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8015c4c2b756811b) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0afa69a00985c6e8 : Universal (edge c8aafd80afbbf313b) 23 :=
  combine_pieces c8aafd80afbbf313b c767e3e2cfe3bc60c c31a315bceec507b8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 14 (by exact @c28f1205d3b3c9e32) (by exact @cae352701552748f8) (by decide) (by decide)

def c67406817e45f5b56 : Rule (edge c794e1505994363f7) :=
  labelled_rule c794e1505994363f7 c69d8d0d152c89ee5 cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem ced83cdb422de45f2 : PortOrder.Middle (edge c3eac62fa5a33198a) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3eac62fa5a33198a) cdf0a28acf3bf3a76 37 17 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (7,2,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (17,12,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3eac62fa5a33198a) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c61161869da722437 : Rule (edge cd62d6a5597271707) :=
  labelled_rule cd62d6a5597271707 c014a5221047c15a2 cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

def c6ef25b31b68886b9 : Rule (edge cd62d6a5597271707) :=
  labelled_rule cd62d6a5597271707 c8fc51f7eb37c7936 cccd066a6520e3343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @ca20811b7eaf2f95b) (by decide) (by decide)

theorem c0e9e4a77c31dd545 : PortOrder.Middle (edge c74300c364189ec18) 39 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c74300c364189ec18) cc675074238b14520 39 17 19 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (18,12,false,0), (19,12,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c74300c364189ec18) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c20e35b07c120f4b9 : Rule (edge c74300c364189ec18) :=
  labelled_rule c74300c364189ec18 c0ac2352b3caf5ecb cccd066a6520e3343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @ca20811b7eaf2f95b) (by decide) (by decide)

def c905b7e04c5dd68f5 : Rule (edge c1c0b4d47d2abdc21) :=
  labelled_rule c1c0b4d47d2abdc21 c24ffee5d32aab04e cccd066a6520e3343 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @ca20811b7eaf2f95b) (by decide) (by decide)

theorem cdd26934a7c660135 : PortOrder.Middle (edge cda15b665f36b297d) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cda15b665f36b297d) cdbccbc9a29336aa9 31 13 17 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (6,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cda15b665f36b297d) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c026e2c0044826a64 : Universal (edge cc9af6e1864ed6a20) 18 :=
  combine_pieces cc9af6e1864ed6a20 c767e3e2cfe3bc60c c42e61edf586c36ee ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 9 (by exact @c28f1205d3b3c9e32) (by exact @c11ab24de65d1e436) (by decide) (by decide)

theorem cb2ff475d83c8404c : PortOrder.Middle (edge c6eeafd37b56d834b) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6eeafd37b56d834b) cf6d1568f002a8136 33 14 19 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (5,3,true,0), (6,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6eeafd37b56d834b) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5fce9ca098e5bef6 : Universal (edge c5ea7514869895562) 20 :=
  combine_pieces c5ea7514869895562 c767e3e2cfe3bc60c c310b72a808fa5a12 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 11 (by exact @c28f1205d3b3c9e32) (by exact @c80bea6bbc2f52a85) (by decide) (by decide)

theorem ce20b914e6799c119 : PortOrder.Middle (edge cd78ea0cd13937b30) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd78ea0cd13937b30) c05a36d9339086429 35 15 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0), (12,11,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (6,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd78ea0cd13937b30) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c92111abe559306c3 : Universal (edge cf01c48bdeb00700b) 23 :=
  combine_pieces cf01c48bdeb00700b c767e3e2cfe3bc60c c1c9b04fb126f54b5 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 14 (by exact @c28f1205d3b3c9e32) (by exact @cd4413e77056e9739) (by decide) (by decide)

def c989659ab3bfc4840 : Rule (edge cd78ea0cd13937b30) :=
  labelled_rule cd78ea0cd13937b30 c7ee418bb889beef0 cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @cb03968306f208b9c) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem c680c35a98ab2388a : PortOrder.Middle (edge ca51802697f9a225a) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca51802697f9a225a) cdf0a28acf3bf3a76 37 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (17,12,false,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca51802697f9a225a) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c96584229d7d0d6c4 : Rule (edge ca51802697f9a225a) :=
  labelled_rule ca51802697f9a225a c7f27ef9b1f26ba5f cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem c3ff44609582dd6e6 : Universal (edge c9f960333a6480ad4) 22 :=
  combine_pieces c9f960333a6480ad4 cccd066a6520e3343 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @ca20811b7eaf2f95b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c50aa63323a187016 : PortOrder.Middle (edge c704b553183dc0903) 39 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c704b553183dc0903) cc675074238b14520 39 17 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (18,12,false,0), (19,12,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c704b553183dc0903) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c48047b6f3dfe15b1 : PortOrder.Middle (edge c9d5d73e73754e76e) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9d5d73e73754e76e) cf6d1568f002a8136 33 14 19 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0), (12,11,false,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (6,3,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9d5d73e73754e76e) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c01bb05ad2266ef74 : Universal (edge c9506a73e5fda9d3b) 21 :=
  combine_pieces c9506a73e5fda9d3b c767e3e2cfe3bc60c c85638d6edbb9e72d ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    16 12 (by exact @c28f1205d3b3c9e32) (by exact @c1e45bf5eb5e505dd) (by decide) (by decide)

def c15e89d096e269af4 : Rule (edge c9d5d73e73754e76e) :=
  labelled_rule c9d5d73e73754e76e c52f71ffa3a6dcd08 cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 20 (by exact @cbfca1ddaeeb0cd98) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem c2b150ca4dd6b974a : PortOrder.Middle (edge c1bb45a4bc0cbb6d6) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1bb45a4bc0cbb6d6) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,12,false,0), (15,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1bb45a4bc0cbb6d6) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5fbf3c949d7e660f : Universal (edge c8a28092b1cbe6e03) 24 :=
  combine_pieces c8a28092b1cbe6e03 c767e3e2cfe3bc60c c68516c0079f9991c ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 15 (by exact @c28f1205d3b3c9e32) (by exact @c916d74d489969eaa) (by decide) (by decide)

def c9e0af67f28c1341b : Rule (edge c1bb45a4bc0cbb6d6) :=
  labelled_rule c1bb45a4bc0cbb6d6 c2be4a491bcf37cda cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @c3c9adf61a4170915) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem c99a2691e494185ac : PortOrder.Middle (edge c4f557e47b81c57ce) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4f557e47b81c57ce) cdf0a28acf3bf3a76 37 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (15,12,false,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4f557e47b81c57ce) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c5d3d460727f82b71 : Rule (edge c4f557e47b81c57ce) :=
  labelled_rule c4f557e47b81c57ce c0b149af1820c471a cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem cce31dcc97c45c263 : Universal (edge c5b9e4c6f5b74d9ca) 22 :=
  combine_pieces c5b9e4c6f5b74d9ca cccd066a6520e3343 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @ca20811b7eaf2f95b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c348f67e5e6ee14aa : PortOrder.Middle (edge c032c3980f29d3936) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c032c3980f29d3936) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c032c3980f29d3936) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cfa482ac98248088c : Rule (edge c032c3980f29d3936) :=
  labelled_rule c032c3980f29d3936 cdc02e8a138f99634 cb0c07b33c59199a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @ca56b91a581e8b1a1) (by exact @c1d4e9e59cd744e91) (by decide) (by decide)

theorem s95cap (r t : ℕ) : s95cost r t≤0 := by
  have core : s95coreCost t≤0 := by unfold s95coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s95coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s95cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem ccf4fb4621ecdc329 : PortOrder.Middle (edge c2d79b75f07c5da4b) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2d79b75f07c5da4b) ce0e01906f151c413 22 9 12 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2d79b75f07c5da4b) (edge c4781a4657d72e7b6) ce0e01906f151c413 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8be4949e64eabf24 : Rule (edge c2d79b75f07c5da4b) :=
  labelled_rule c2d79b75f07c5da4b c83f94773871d9189 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5fa4f576e855238c : Rule (edge c2d79b75f07c5da4b) :=
  labelled_rule c2d79b75f07c5da4b c506505ea77394bb5 cc561539182b4e514 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cdcd64b9ce917145b) (by decide) (by decide)

noncomputable def c9b3132544f1a453c : PortOrder.Rule (edge ca944010c12faf6c9) :=
  PortOrder.labelled ca944010c12faf6c9 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c2f86802562a16d00 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca944010c12faf6c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5) p)) (c2f86802562a16d00 e.1) (c2f86802562a16d00 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd610cbd9b27426ff : PortOrder.Rule (edge cf4757520ec59d603) :=
  PortOrder.labelled cf4757520ec59d603 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    cc0a1bfa5eb453f0a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf4757520ec59d603.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c83f94773871d9189 c506505ea77394bb5) p)) (cc0a1bfa5eb453f0a e.1) (cc0a1bfa5eb453f0a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca8367129c896486d : PortOrder.Rule (edge cd89153f104c23695) :=
  PortOrder.labelled cd89153f104c23695 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c443887e1b7bac278 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd89153f104c23695.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c83f94773871d9189 c506505ea77394bb5) p)) (c443887e1b7bac278 e.1) (c443887e1b7bac278 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9f37e83e773bbd84 : PortOrder.Rule (edge cf0ddacf20d5f4759) :=
  PortOrder.labelled cf0ddacf20d5f4759 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c42b2d2c1a0679ff3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf0ddacf20d5f4759.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c83f94773871d9189 c506505ea77394bb5) p)) (c42b2d2c1a0679ff3 e.1) (c42b2d2c1a0679ff3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7b9ef4d374997ca4 : PortOrder.Rule (edge c26abffbcea4352c8) :=
  PortOrder.labelled c26abffbcea4352c8 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c73856dbef4d78dd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c26abffbcea4352c8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c83f94773871d9189 c506505ea77394bb5) p)) (c73856dbef4d78dd0 e.1) (c73856dbef4d78dd0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c85ce2396277b1269 : PortOrder.Rule (edge cb693ab6879200565) :=
  PortOrder.labelled cb693ab6879200565 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c056af2e0bbe010fd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb693ab6879200565.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c83f94773871d9189 c506505ea77394bb5) p)) (c056af2e0bbe010fd e.1) (c056af2e0bbe010fd e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd80efafd63ca26ad : PortOrder.Rule (edge c30874e0d1f7d8662) :=
  PortOrder.labelled c30874e0d1f7d8662 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 13 0) (PortOrder.four 0 20 13 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c83f94773871d9189 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c7e7b126401922529 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c30874e0d1f7d8662.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c83f94773871d9189 c506505ea77394bb5) p)) (c7e7b126401922529 e.1) (c7e7b126401922529 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0d0a4e1d299875be : PortOrder.Rule (edge ccddf7a3a4c535941) :=
  PortOrder.labelled ccddf7a3a4c535941 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    c614506f474b4bfa7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccddf7a3a4c535941.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c54e61aeab53a860b c506505ea77394bb5) p)) (c614506f474b4bfa7 e.1) (c614506f474b4bfa7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c34240b3b5c31cba8 : PortOrder.Rule (edge ccddf7a3a4c535941) :=
  PortOrder.labelled ccddf7a3a4c535941 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c83f94773871d9189 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    cf06814f81577b7af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccddf7a3a4c535941.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c83f94773871d9189 c506505ea77394bb5) p)) (cf06814f81577b7af e.1) (cf06814f81577b7af e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb501241329d58155 : PortOrder.Middle (edge c7d2dd10cfe78d90a) 31 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7d2dd10cfe78d90a) c5e0c34434e26544f 31 11 17 {7}
    [(2,7,false,0), (8,7,true,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (4,3,false,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (5,3,false,0), (6,3,false,0), (9,7,true,0), (10,7,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7d2dd10cfe78d90a) (edge c4781a4657d72e7b6) c5e0c34434e26544f {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbd4fc2231d52eca4 : Universal (edge c67223ac0342a4a78) 18 :=
  combine_pieces c67223ac0342a4a78 c7418b8638e50187b c94e1419f57c5c8e4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 11 (by exact @cbb14a10011d92a8e) (by exact @c88596e19210ddeab) (by decide) (by decide)

theorem c3d8bba1a67f1f7dc : PortOrder.Middle (edge cf24d179d55cc70e9) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf24d179d55cc70e9) c82720851c45fcf12 33 12 18 {7}
    [(2,7,false,0), (8,7,true,0), (9,7,true,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (4,3,false,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (5,3,false,0), (6,3,false,0), (10,7,true,0), (16,7,true,0), (17,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf24d179d55cc70e9) (edge c4781a4657d72e7b6) c82720851c45fcf12 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4f5bc727db0ed4a5 : PortOrder.Middle (edge cf21e6e5cf67db34e) 36 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf21e6e5cf67db34e) c6a49c017c90e2dc9 36 16 21 {3}
    [(2,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (16,7,false,0), (17,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (18,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf21e6e5cf67db34e) (edge c4781a4657d72e7b6) c6a49c017c90e2dc9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1d0770f1faa9f4a3 : PortOrder.Middle (edge c1b529071774e490a) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1b529071774e490a) c84dce671f166a200 37 15 20 {7}
    [(2,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (4,3,false,0), (5,3,false,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (6,3,false,0), (17,7,true,0), (18,7,true,0), (19,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1b529071774e490a) (edge c4781a4657d72e7b6) c84dce671f166a200 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5c5e5bf10de15b05 : Universal (edge ce8983383585c78fd) 21 :=
  combine_pieces ce8983383585c78fd c014a5221047c15a2 c83f94773871d9189 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @c2b47d0dc708b7aa6) (by decide) (by decide)

theorem c2e9d90992dc264b4 : PortOrder.Middle (edge cc5068d8a159caaed) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc5068d8a159caaed) c60ba4d35e44735a3 39 17 21 {7}
    [(2,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (18,7,true,0), (19,7,true,0), (20,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc5068d8a159caaed) (edge c4781a4657d72e7b6) c60ba4d35e44735a3 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb6c8e271e3ae5bff : PortOrder.Middle (edge c2c297ccd80e2a92b) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2c297ccd80e2a92b) cbf0a44b942f469bb 41 19 22 {7}
    [(2,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0), (18,7,true,0), (19,7,true,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (20,7,true,0), (21,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2c297ccd80e2a92b) (edge c4781a4657d72e7b6) cbf0a44b942f469bb {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7db992d0e0bd798c : Universal (edge cd17a75ed7ec89f10) 14 :=
  combine_pieces cd17a75ed7ec89f10 c7418b8638e50187b cab09b8411fb99fe2 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 4]).get
    12 7 (by exact @cbb14a10011d92a8e) (by exact @c30a81c0e10b8ef08) (by decide) (by decide)

noncomputable def c8b9fd539558a1a09 : PortOrder.Rule (edge c2eff4c8dda52a807) :=
  PortOrder.labelled c2eff4c8dda52a807 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 13 0) (PortOrder.four 15 1 14 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c83f94773871d9189 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c14e6177c3a7d5516 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2eff4c8dda52a807.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c83f94773871d9189 c506505ea77394bb5) p)) (c14e6177c3a7d5516 e.1) (c14e6177c3a7d5516 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4a45b196f3b1875a : PortOrder.Middle (edge c9c4b9153c3a248db) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9c4b9153c3a248db) c5fa71c215114e8e9 33 14 19 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,7,false,0), (5,3,true,0), (6,3,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9c4b9153c3a248db) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5b90c970389d70e2 : PortOrder.Middle (edge caa46ec0882cb3948) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge caa46ec0882cb3948) c88e487b468428362 20 8 11 {7}
    [(2,7,false,0), (8,7,true,0), (1,2,true,0), (3,2,true,0), (0,1,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,7,true,0), (10,7,true,0), (12,7,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caa46ec0882cb3948) (edge c4781a4657d72e7b6) c88e487b468428362 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c93797f7e2880c3fb : Universal (edge ce956fe6314621145) 12 :=
  combine_pieces ce956fe6314621145 ca282e1e1c9e3dbd2 c5d3ece7086089b35 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @cc5ecbedd8b054a9b) (by exact @cc0408e9c402fb505) (by decide) (by decide)

theorem c6b7d082409c5532a : PortOrder.Middle (edge cbc24d2915519006c) 36 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbc24d2915519006c) c6a49c017c90e2dc9 36 16 21 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (16,7,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,7,false,0), (18,7,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbc24d2915519006c) (edge c4781a4657d72e7b6) c6a49c017c90e2dc9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfd9fb90b8390ff87 : PortOrder.Middle (edge c6fc7e6abba4b3a41) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6fc7e6abba4b3a41) c36bd2ea1caec964c 37 16 21 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (17,7,false,0), (18,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (19,7,false,0), (5,3,true,0), (6,3,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6fc7e6abba4b3a41) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1f1e898aaa9eab8f : PortOrder.Middle (edge c80db3b3e52a57df1) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c80db3b3e52a57df1) c3183eee3eecbfe85 39 17 21 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (17,7,false,0), (18,7,false,0), (19,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (20,7,false,0), (6,3,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c80db3b3e52a57df1) (edge c4781a4657d72e7b6) c3183eee3eecbfe85 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5c583df4c9530460 : PortOrder.Middle (edge c1494fb302915817a) 33 14 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1494fb302915817a) c5fa71c215114e8e9 33 14 20 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (16,7,true,0), (8,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,7,false,0), (10,7,false,0), (5,3,true,0), (6,3,true,0), (17,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1494fb302915817a) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def ca54d848f210cf14e : PortOrder.Rule (edge cc50aaf290e00fad4) :=
  PortOrder.labelled cc50aaf290e00fad4 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 4 17 17 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c83f94773871d9189 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c3ff15ed43a0d4114 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc50aaf290e00fad4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c83f94773871d9189 c506505ea77394bb5) p)) (c3ff15ed43a0d4114 e.1) (c3ff15ed43a0d4114 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb2c1f02b3736012a : PortOrder.Middle (edge c2912ff79c399f5e1) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2912ff79c399f5e1) c36bd2ea1caec964c 37 16 21 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (16,7,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,0,false,0), (12,11,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (18,7,false,0), (19,7,false,0), (6,3,true,0), (17,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2912ff79c399f5e1) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def c460fe9eb98521486 : PortOrder.Rule (edge cc72ac3d7dcaa9643) :=
  PortOrder.labelled cc72ac3d7dcaa9643 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 13 0) (PortOrder.four 3 17 16 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c2b5f84b155add1cc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc72ac3d7dcaa9643.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5) p)) (c2b5f84b155add1cc e.1) (c2b5f84b155add1cc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6f95f210eac4a47e : PortOrder.Rule (edge cc72ac3d7dcaa9643) :=
  PortOrder.labelled cc72ac3d7dcaa9643 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 13 0) (PortOrder.four 17 3 16 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c2b47d0dc708b7aa6) (by exact @c7227043c9b76d235))
    c2b5f84b155add1cc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc72ac3d7dcaa9643.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c83f94773871d9189 c506505ea77394bb5) p)) (c2b5f84b155add1cc e.1) (c2b5f84b155add1cc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s96cap (r t : ℕ) : s96cost r t≤1 := by
  have core : s96coreCost t≤0 := by unfold s96coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s96coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s96cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c1f725c3438105980 : PortOrder.Middle (edge c341e2518fe2d79e5) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c341e2518fe2d79e5) c015910a651d8bea8 21 8 10 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c341e2518fe2d79e5) (edge c4781a4657d72e7b6) c015910a651d8bea8 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c04a245816b9e396e : Universal (edge c8bde85d50a35d913) 13 :=
  combine_pieces c8bde85d50a35d913 c3ff229ff4fee737b c5653410f4c615d03 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @ce7a12374f1d9759f) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem cbf2e1a3895f1d38a : Universal (edge cb65753d89cd7e614) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cb65753d89cd7e614) 24 _ R ht size
  intro U _ R ht size
  exact c0702729a00fc251c.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c96ab2aaf934c434e : Universal (edge cb8a5b2f20d243964) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cb8a5b2f20d243964) 26 _ R ht size
  intro U _ R ht size
  exact cf12115b1ebc8c00e.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def ccdecbaadac967287 : PortOrder.Rule (edge c0dd717827b9f810a) :=
  PortOrder.labelled c0dd717827b9f810a (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    c9212c235f645178a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0dd717827b9f810a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c54e61aeab53a860b c506505ea77394bb5) p)) (c9212c235f645178a e.1) (c9212c235f645178a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd7e2269a866cefd6 : PortOrder.Rule (edge cf5700415292a877a) :=
  PortOrder.labelled cf5700415292a877a (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    cc0a1bfa5eb453f0a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf5700415292a877a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c54e61aeab53a860b c506505ea77394bb5) p)) (cc0a1bfa5eb453f0a e.1) (cc0a1bfa5eb453f0a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca3519edec3064fa1 : PortOrder.Rule (edge c507fc07308a0a654) :=
  PortOrder.labelled c507fc07308a0a654 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    c443887e1b7bac278 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c507fc07308a0a654.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c54e61aeab53a860b c506505ea77394bb5) p)) (c443887e1b7bac278 e.1) (c443887e1b7bac278 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c28b9b264d31e65c0 : PortOrder.Rule (edge cfb89e5388a3cf64e) :=
  PortOrder.labelled cfb89e5388a3cf64e (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    c42b2d2c1a0679ff3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfb89e5388a3cf64e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c54e61aeab53a860b c506505ea77394bb5) p)) (c42b2d2c1a0679ff3 e.1) (c42b2d2c1a0679ff3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cab71f00da4c8b410 : PortOrder.Rule (edge c4536156cdaf0b5d2) :=
  PortOrder.labelled c4536156cdaf0b5d2 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    c73856dbef4d78dd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4536156cdaf0b5d2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c54e61aeab53a860b c506505ea77394bb5) p)) (c73856dbef4d78dd0 e.1) (c73856dbef4d78dd0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c33f4b495d87b3286 : PortOrder.Rule (edge cd3343cc60ac14998) :=
  PortOrder.labelled cd3343cc60ac14998 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c54e61aeab53a860b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c54e61aeab53a860b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c2eef11a1728237c4) (by exact @c7227043c9b76d235))
    c056af2e0bbe010fd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3343cc60ac14998.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c54e61aeab53a860b c506505ea77394bb5) p)) (c056af2e0bbe010fd e.1) (c056af2e0bbe010fd e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c7888db9e1cc6d86e : PortOrder.Middle (edge c3afcb9c9e4d88ed1) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3afcb9c9e4d88ed1) c866dbe6ff8fedb57 29 11 16 {3}
    [(2,3,false,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3afcb9c9e4d88ed1) (edge c4781a4657d72e7b6) c866dbe6ff8fedb57 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb416eb1bdbf1c956 : Rule (edge c056098cd0ff0f048) :=
  labelled_rule c056098cd0ff0f048 c439c5654ee90992a c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c3325262c8130b6a2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c64b8044fb5cefac6 : PortOrder.Middle (edge cecef551d6b26bd0d) 31 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cecef551d6b26bd0d) c7b6b37f30bb0c9ca 31 11 17 {3}
    [(2,3,false,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cecef551d6b26bd0d) (edge c4781a4657d72e7b6) c7b6b37f30bb0c9ca {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c0dea0582cfe8a3b0 : Rule (edge cef41208a24706474) :=
  labelled_rule cef41208a24706474 c6f7dbd06a0444e06 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c283a6fac97974e01) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c62393677dc167818 : Universal (edge c33fe30fccd4eabf9) 20 :=
  combine_pieces c33fe30fccd4eabf9 c4bf2f3ef40ac2607 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 10 (by exact @c0e1b88f2793975ff) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c133a8312e84a43b6 : PortOrder.Middle (edge c00c099fa70ac283e) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c00c099fa70ac283e) c5fa71c215114e8e9 33 12 18 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c00c099fa70ac283e) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca2cacc35781e6eac : PortOrder.Middle (edge c68e45607f6d17e33) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c68e45607f6d17e33) c05a36d9339086429 35 14 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c68e45607f6d17e33) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdb8ace772393126a : PortOrder.Middle (edge cd308cb5a10ad044c) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd308cb5a10ad044c) c36bd2ea1caec964c 37 16 20 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (18,3,true,0), (19,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd308cb5a10ad044c) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1f5a2218e364319f : Universal (edge ca2d0b032840bbce3) 21 :=
  combine_pieces ca2d0b032840bbce3 c014a5221047c15a2 c54e61aeab53a860b ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @c2eef11a1728237c4) (by decide) (by decide)

theorem c8f8dcdf1af6ba15a : PortOrder.Middle (edge cc6d5dace777ae28f) 39 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc6d5dace777ae28f) c3183eee3eecbfe85 39 18 21 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (19,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (20,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc6d5dace777ae28f) (edge c4781a4657d72e7b6) c3183eee3eecbfe85 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc6b9bcff81dc9c04 : PortOrder.Middle (edge cff31dceb4081c4da) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff31dceb4081c4da) cdbccbc9a29336aa9 31 13 17 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (6,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff31dceb4081c4da) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cbe97bbdd8358e4c5 : Rule (edge c4f09fed343013402) :=
  labelled_rule c4f09fed343013402 ca454ed080ea2f379 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c4022a609cfdeabef) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c77b53855da0ba028 : PortOrder.Middle (edge cc8f150c4fca6d58e) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc8f150c4fca6d58e) c795ee7a0a01f3038 18 8 10 {3}
    [(2,3,false,0), (4,3,true,0), (11,3,false,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc8f150c4fca6d58e) (edge c4781a4657d72e7b6) c795ee7a0a01f3038 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c23051b1b9177dd75 : Universal (edge c962d12b3deafe94f) 11 :=
  combine_pieces c962d12b3deafe94f cab09b8411fb99fe2 cbb020daf01315505 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4]).get
    7 6 (by exact @c30a81c0e10b8ef08) (by exact @c437c99f72ec7b96f) (by decide) (by decide)

theorem cf6ea25ee4ce70ba7 : PortOrder.Middle (edge cba83d60c97f75e26) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cba83d60c97f75e26) c5fa71c215114e8e9 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (6,3,true,0), (17,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cba83d60c97f75e26) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb486748d42abb954 : Universal (edge cbf9fffae2afb0fd7) 8 :=
  combine_pieces cbf9fffae2afb0fd7 c4c9061dec054df8a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @c1dbb15e6b89d8a68) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c24d659d574e92fb8 : Rule (edge c9f8b1a303818e329) :=
  labelled_rule c9f8b1a303818e329 c4038fb9b25c265fd c7a683a3c729b1e65 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c9313e14dfd47b9ef) (by decide) (by decide)

def ca0be7c3b8f0a987a : Rule (edge c9f8b1a303818e329) :=
  labelled_rule c9f8b1a303818e329 c318e866e782d32cc c16c79a23bb67a484 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem cbe9097cccc47d183 : PortOrder.Middle (edge ccc965bdee531f0bb) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccc965bdee531f0bb) c05a36d9339086429 35 14 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (17,3,true,0), (18,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccc965bdee531f0bb) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbbea7a9f3377bdd2 : PortOrder.Middle (edge c3edb7b715fa51c5f) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3edb7b715fa51c5f) c36bd2ea1caec964c 37 16 20 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (19,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3edb7b715fa51c5f) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2957be5718c703e1 : PortOrder.Middle (edge cd610ee590690d8b0) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd610ee590690d8b0) c5fa71c215114e8e9 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (6,3,true,0), (16,3,false,0), (17,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd610ee590690d8b0) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca4980fadb163d9d1 : Universal (edge c81d5432ff34a94c6) 10 :=
  combine_pieces c81d5432ff34a94c6 c9d3f72ae8f0853bf c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @c1c5e3c023ea9ac56) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cdf631f74dcb8184a : Universal (edge cfdbf03f0126e2da0) 8 :=
  combine_pieces cfdbf03f0126e2da0 c4c9061dec054df8a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @c1dbb15e6b89d8a68) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c3fef90aa119527ca : Universal (edge c168bc95f445c337e) 15 :=
  combine_pieces c168bc95f445c337e c5ea2dc64db39e99a c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @c5164ea1924a31920) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cc2b41903abe4a19f : Rule (edge c4f1578ecf133c2c7) :=
  labelled_rule c4f1578ecf133c2c7 c333a878e83ea8d96 ca69b09987aa01ac7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c9edb29620848f7a9) (by decide) (by decide)

theorem cadd76e8b848eac36 : PortOrder.Middle (edge c9dc83831fce0ce4a) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9dc83831fce0ce4a) c05a36d9339086429 35 14 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (7,2,true,0), (0,1,false,0), (8,7,true,0), (9,7,true,0), (11,0,true,0), (12,11,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (18,3,true,0), (16,3,false,0), (17,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9dc83831fce0ce4a) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5f0157840fc418c9 : Universal (edge c4a5316be1a32a5dd) 22 :=
  combine_pieces c4a5316be1a32a5dd cf613af35664ffcfa c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @c674a25342f21412b) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem s97cap (r t : ℕ) : s97cost r t≤0 := by
  have core : s97coreCost t≤0 := by unfold s97coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s97coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s97cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem s98cap (r t : ℕ) : s98cost r t≤0 := by
  have core : s98coreCost t≤0 := by unfold s98coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s98coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s98cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem ce2cac09439eb8773 : PortOrder.Middle (edge c7d67eba4a3b8f32b) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7d67eba4a3b8f32b) cc1f1f139a48c944e 26 12 15 {9}
    [(8,9,true,0), (10,9,true,0), (1,8,false,0), (2,1,true,0), (0,2,false,0), (3,2,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (11,9,true,0), (13,0,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7d67eba4a3b8f32b) (edge c4781a4657d72e7b6) cc1f1f139a48c944e {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9bdea83d1d4faf92 : Universal (edge cb8e9079ee98e9cfd) 14 :=
  combine_pieces cb8e9079ee98e9cfd c5ddd5c13f98b8f81 c76d9d1fdd763d96f ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 6]).get
    10 8 (by exact @c32a096cfe7a315f3) (by exact @c104d9363c3609166) (by decide) (by decide)

theorem cef1c77b082229974 : Universal (edge cae59a2b29aa35622) 16 :=
  combine_pieces cae59a2b29aa35622 cf5ac2ab26de0635f ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    14 8 (by exact @c0988648930beaf0f) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c1a0999ca70a79868 : PortOrder.Middle (edge cde422ba49201fbb9) 28 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cde422ba49201fbb9) c03f2892e54b41754 28 13 16 {9}
    [(8,9,true,0), (10,9,true,0), (11,9,true,0), (1,8,false,0), (2,1,true,0), (0,2,false,0), (3,2,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (13,0,true,0), (14,0,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cde422ba49201fbb9) (edge c4781a4657d72e7b6) c03f2892e54b41754 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c42cf291ea33cb1a2 : Rule (edge cde422ba49201fbb9) :=
  labelled_rule cde422ba49201fbb9 cb35559de12c7923a c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c59c29a2dc01626ad) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0853be1fc3f94800 : Rule (edge c1a958d0a3ce75655) :=
  labelled_rule c1a958d0a3ce75655 c8ac1357cbe1869c3 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @cf83bc73962f61579) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb7046055014ebdcd : PortOrder.Middle (edge c3f4aaab829da4819) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3f4aaab829da4819) cce87376e1a4ba37e 29 11 16 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3f4aaab829da4819) (edge c4781a4657d72e7b6) cce87376e1a4ba37e {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ced0f196d37b5187d : Universal (edge c55c8bfdaaa21c7e9) 17 :=
  combine_pieces c55c8bfdaaa21c7e9 c5ddd5c13f98b8f81 cd26479f091f151f0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @c32a096cfe7a315f3) (by exact @c2a0fe8097710f5bb) (by decide) (by decide)

theorem cba41388d70c956d9 : PortOrder.Middle (edge c6d23836f127d97fa) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6d23836f127d97fa) c406bf5c9e75c1b91 16 6 8 {6}
    [(0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6d23836f127d97fa) (edge c4781a4657d72e7b6) c406bf5c9e75c1b91 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c08e0bb36c4357d3c : Universal (edge c840043ceb979309d) 9 :=
  combine_pieces c840043ceb979309d c9ccb01468c3fceac c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @c443124cb0b2551c5) (by exact @c23283b870e88006f) (by decide) (by decide)

def cff20751a68087d83 : Rule (edge cca5f3e1c1227d7de) :=
  labelled_rule cca5f3e1c1227d7de c506505ea77394bb5 cacca419642a5e68c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c9dce2a970873a9f6) (by decide) (by decide)

def c9b185484f9c2ca5d : Rule (edge cca5f3e1c1227d7de) :=
  labelled_rule cca5f3e1c1227d7de c333a878e83ea8d96 c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @c23283b870e88006f) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem cc6a68ed1c315a366 : PortOrder.Middle (edge cf0a51ee7b57d8467) 31 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf0a51ee7b57d8467) c5e0c34434e26544f 31 12 18 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf0a51ee7b57d8467) (edge c4781a4657d72e7b6) c5e0c34434e26544f {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7b20f0d71d22f24c : PortOrder.Middle (edge c8dec172267d652b8) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8dec172267d652b8) c8be27efc90b06dc5 18 8 9 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8dec172267d652b8) (edge c4781a4657d72e7b6) c8be27efc90b06dc5 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9449261d23cc8069 : Rule (edge cd24ad86af7d56682) :=
  labelled_rule cd24ad86af7d56682 cfab5c49132e2c085 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c7835a2243d65cc0c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def caeec4c4d6c36062e : Rule (edge cd24ad86af7d56682) :=
  labelled_rule cd24ad86af7d56682 c4038fb9b25c265fd c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c6cc4e6fa9928413d : Universal (edge c0508e7371d0f25e5) 19 :=
  combine_pieces c0508e7371d0f25e5 c5ddd5c13f98b8f81 c806c62663f225da8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 9]).get
    10 13 (by exact @c32a096cfe7a315f3) (by exact @c24a43152775a63cf) (by decide) (by decide)

theorem cd0b82308c4533683 : PortOrder.Middle (edge caef3fc48d4366d91) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge caef3fc48d4366d91) c82720851c45fcf12 33 13 19 {7}
    [(1,7,false,0), (8,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caef3fc48d4366d91) (edge c4781a4657d72e7b6) c82720851c45fcf12 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c14e4149ebc118a2f : PortOrder.Middle (edge c579ba573a03654a6) 36 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c579ba573a03654a6) c677b967e0f265d43 36 15 20 {12}
    [(11,12,true,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (16,7,false,0), (17,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (18,7,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c579ba573a03654a6) (edge c4781a4657d72e7b6) c677b967e0f265d43 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccdaa842a0ba4cf67 : Rule (edge ce1ed188c6652623d) :=
  labelled_rule ce1ed188c6652623d c610b7f39ce6e06a1 c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c9c75d31c4eda432b : PortOrder.Middle (edge ca7ce1ed9074c2f0b) 38 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca7ce1ed9074c2f0b) cf6872402ceb2365b 38 16 21 {12}
    [(11,12,true,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (16,7,false,0), (17,7,false,0), (18,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (19,7,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca7ce1ed9074c2f0b) (edge c4781a4657d72e7b6) cf6872402ceb2365b {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c924a6453e4c9b76c : Rule (edge cb6f50941d1fe69a4) :=
  labelled_rule cb6f50941d1fe69a4 c8fc51f7eb37c7936 c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c2905d35088895d59 : PortOrder.Middle (edge c73be6175b6a32108) 39 17 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c73be6175b6a32108) c60ba4d35e44735a3 39 17 22 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (6,3,true,0), (18,7,true,0), (19,7,true,0), (20,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c73be6175b6a32108) (edge c4781a4657d72e7b6) c60ba4d35e44735a3 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd29b795a9efcf126 : Rule (edge cfa72af6dd10b3bcd) :=
  labelled_rule cfa72af6dd10b3bcd c0ac2352b3caf5ecb c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 10 (by exact @ca55cf2462b51fe6b) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem c0ef1c89263856b46 : PortOrder.Middle (edge cc35911f968070f91) 41 19 23 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc35911f968070f91) cbf0a44b942f469bb 41 19 23 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0), (18,7,true,0), (19,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (5,3,true,0), (6,3,true,0), (20,7,true,0), (21,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc35911f968070f91) (edge c4781a4657d72e7b6) cbf0a44b942f469bb {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 23 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cbbd78630eb440a2c : Rule (edge cef8fb465ea6508e7) :=
  labelled_rule cef8fb465ea6508e7 c24ffee5d32aab04e c3ff229ff4fee737b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 10 (by exact @c60bb4394bdb7f8aa) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

theorem cd8ca30966f2703b8 : PortOrder.Middle (edge c1dbea9024bd5feba) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1dbea9024bd5feba) c867746e526138f54 31 13 18 {12}
    [(11,12,true,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,7,false,0), (14,12,true,0), (15,12,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1dbea9024bd5feba) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c744975b475601626 : Universal (edge ca220933ae2530aed) 18 :=
  combine_pieces ca220933ae2530aed c5ddd5c13f98b8f81 c000912d4fe8ff89d ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 9]).get
    10 12 (by exact @c32a096cfe7a315f3) (by exact @c45938d458e7981d5) (by decide) (by decide)

theorem cec724d7a894be203 : PortOrder.Middle (edge c0883da00d786cf08) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0883da00d786cf08) c4ebe8a20e51268a3 33 13 19 {12}
    [(11,12,true,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,7,false,0), (14,12,true,0), (15,12,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0883da00d786cf08) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca4bb292ddf1110e4 : Universal (edge c7c818ff6e40ab2a4) 17 :=
  combine_pieces c7c818ff6e40ab2a4 c5ddd5c13f98b8f81 c7ee418bb889beef0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6]).get
    10 11 (by exact @c32a096cfe7a315f3) (by exact @cb03968306f208b9c) (by decide) (by decide)

theorem ccd05ed773426854f : Universal (edge ce3b4568c2f0864db) 18 :=
  combine_pieces ce3b4568c2f0864db c7f27ef9b1f26ba5f c5ddd5c13f98b8f81 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 10 (by exact @c5386fa7250073d7f) (by exact @c32a096cfe7a315f3) (by decide) (by decide)

theorem ca2f412f03d3b586b : PortOrder.Middle (edge c58e4b881923a3c0f) 39 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c58e4b881923a3c0f) cc675074238b14520 39 16 21 {12}
    [(11,12,true,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (17,7,false,0), (18,7,false,0), (19,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (20,7,false,0), (15,12,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c58e4b881923a3c0f) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc6da7d2e77c58680 : Rule (edge cce6366031d6bca25) :=
  labelled_rule cce6366031d6bca25 c8fc51f7eb37c7936 cf0e5a0877432669e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @c961a1b9b6790a2f7) (by decide) (by decide)

theorem ce8b5cccd1b4250f1 : Universal (edge c2cdba9b555e4964f) 15 :=
  combine_pieces c2cdba9b555e4964f c5ddd5c13f98b8f81 c52f71ffa3a6dcd08 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5]).get
    10 9 (by exact @c32a096cfe7a315f3) (by exact @cbfca1ddaeeb0cd98) (by decide) (by decide)

theorem cfe9dc37b31c8dbd6 : Universal (edge c012678cbc872b4fa) 17 :=
  combine_pieces c012678cbc872b4fa c5ddd5c13f98b8f81 c2be4a491bcf37cda ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4, .inr 5, .inr 6]).get
    10 11 (by exact @c32a096cfe7a315f3) (by exact @c3c9adf61a4170915) (by decide) (by decide)

theorem s99cap (r t : ℕ) : s99cost r t≤1 := by
  have core : s99coreCost t≤0 := by unfold s99coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s99coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s99cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c51cc73993e80a872 : Universal (edge cdc777288a380af6f) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cdc777288a380af6f) 24 _ R ht size
  intro U _ R ht size
  exact c33b0a26ed8657322.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb7687560dd3f7a06 : Universal (edge c162e3e082bd36d94) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c162e3e082bd36d94) 26 _ R ht size
  intro U _ R ht size
  exact c2f45ac6cd32a46b4.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c3e41e9613b99454d : Universal (edge c640d30b041acf76c) 13 :=
  combine_pieces c640d30b041acf76c cae44a7f27cdab4cf cc531506281b4af44 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @ca6fc69eb2a5240a9) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

theorem c5cb7ef991ac3904a : PortOrder.Middle (edge c2146fb5ff48a2774) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2146fb5ff48a2774) cce87376e1a4ba37e 29 12 16 {7}
    [(1,7,false,0), (8,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2146fb5ff48a2774) (edge c4781a4657d72e7b6) cce87376e1a4ba37e {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c19f5fca80705c754 : PortOrder.Middle (edge c4092b3b44cbb94ef) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4092b3b44cbb94ef) c9584cfd59936a221 31 13 17 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (16,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4092b3b44cbb94ef) (edge c4781a4657d72e7b6) c9584cfd59936a221 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c85faf2a1891f9d65 : PortOrder.Middle (edge c477c3310f8611311) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c477c3310f8611311) c9c893a840ab6d972 33 13 18 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c477c3310f8611311) (edge c4781a4657d72e7b6) c9c893a840ab6d972 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c79dfa7a70fa6c455 : PortOrder.Middle (edge c79fb0709fef746ce) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c79fb0709fef746ce) c5be861c696bc1ee3 35 15 19 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (17,7,true,0), (18,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c79fb0709fef746ce) (edge c4781a4657d72e7b6) c5be861c696bc1ee3 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c590e09870a253059 : PortOrder.Middle (edge c3edf777664cf99bb) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3edf777664cf99bb) c84dce671f166a200 37 16 20 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (18,7,true,0), (19,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3edf777664cf99bb) (edge c4781a4657d72e7b6) c84dce671f166a200 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c46afc618b349d969 : PortOrder.Middle (edge cea4d7b054e34dc87) 39 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cea4d7b054e34dc87) c60ba4d35e44735a3 39 18 21 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,7,true,0), (17,7,true,0), (18,7,true,0), (19,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (20,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cea4d7b054e34dc87) (edge c4781a4657d72e7b6) c60ba4d35e44735a3 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb8494c2c9a79892d : PortOrder.Middle (edge c705f3bff59c20c0d) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c705f3bff59c20c0d) c9584cfd59936a221 31 13 17 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (10,7,true,0), (16,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c705f3bff59c20c0d) (edge c4781a4657d72e7b6) c9584cfd59936a221 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3d522f5f4dddcd96 : Universal (edge cca8b29a6eed2ecf1) 13 :=
  combine_pieces cca8b29a6eed2ecf1 cc531506281b4af44 cab09b8411fb99fe2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 4]).get
    8 7 (by exact @cdba02a2d3fcc6a33) (by exact @c30a81c0e10b8ef08) (by decide) (by decide)

theorem c2b48f190b19dc8f1 : PortOrder.Middle (edge c3820dc8fab60d906) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3820dc8fab60d906) c9c893a840ab6d972 33 14 18 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (17,7,true,0), (16,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3820dc8fab60d906) (edge c4781a4657d72e7b6) c9c893a840ab6d972 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c75549908aa47fce6 : Universal (edge c393d41f6ba04cf9f) 14 :=
  combine_pieces c393d41f6ba04cf9f ca282e1e1c9e3dbd2 cc531506281b4af44 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

theorem ca57b7062df68c4f2 : PortOrder.Middle (edge c6883dc337259217e) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6883dc337259217e) c5be861c696bc1ee3 35 15 19 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (17,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (18,7,true,0), (16,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6883dc337259217e) (edge c4781a4657d72e7b6) c5be861c696bc1ee3 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd0d35ab428e12666 : Universal (edge ca50eb105bffc9532) 14 :=
  combine_pieces ca50eb105bffc9532 c1e9a23e9944f1979 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @cc1895bc35dc55235) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cf478a61ce26eed73 : Rule (edge c5f1d1b975d8d5a16) :=
  labelled_rule c5f1d1b975d8d5a16 c23c160a343dda29e cf0e5a0877432669e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c961a1b9b6790a2f7) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

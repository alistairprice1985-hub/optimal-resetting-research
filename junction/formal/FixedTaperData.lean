import FixedEnd
import TaperTotal

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

def first (rev : Bool) (x y : R) : R := if rev then y else x
def last (rev : Bool) (x y : R) : R := if rev then x else y

structure Receipt (rev : Bool) (b c a g B : R)
    (C S Y : R → R → R) (H₁ H₂ M : R → R) : Prop where
  left : ∀ r,0≤r → 0≤H₁ r
  right : ∀ r,0≤r → 0≤H₂ r
  origin : B<b*a*g*M 0
  clock : ∀ r,0≤r → b*a*g*r*M r=b*a*g*(C r 1-1)+
    poly (a*first rev (S r 1) (vertical b c C Y r))
         (g*last rev (S r 1) (vertical b c C Y r))
         (joint b c S Y r) (H₁ r) (H₂ r)

structure Setup (rev : Bool) (n : Nat) (a g e₀ H s₀ D d₀ t h B₀ d s B L b : R) : Prop where
  growth : Growth n H s₀ D d₀ t h B₀
  ep : 0<e₀
  cap : e₀≤1
  freq : d=e₀*d₀
  cost : B*e₀^2=B₀
  span : 120*(n:R)*d≤s
  sum : a+g=2
  gp : 0<g
  unit : g≤1
  cases : (rev=false ∧ a=1 ∧ g=1 ∧ e₀=1) ∨ (H=1 ∧ 10^14*e₀≤1 ∧ 2*g≤1)
  bp : 0<b
  large : 1≤L
  limit : 1+24*B^2/(b*a*g)≤L^2
  cutoff : 10000*(n:R)≤d*L

end Optical.Taper.Fixed

import PreciseCase
import PreciseRange
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

open YLow (Jet)
variable {w₀ w₁ w₂ : R → R}
variable {U V P : R → Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable (model:Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)

open BarrierCap
variable [Euclidean R] {f:R→R}

def price (R:Type) [Field R] (i p j:Nat):R :=
  10^25*((i:R)+((j:R)+1)*((p:R)+1))

theorem costs (i p j:Nat) :
    (2:R)≤price R i p j ∧
    10^15*((p:R)+1)+(p:R)+1000+2+8*(j:R)*((p:R)+4)+600*((p:R)+1)≤price R i p j ∧
    2*(i:R)+24+10^24*((p:R)+1)+2+8*(j:R)*((p:R)+4)+600*((p:R)+1)≤price R i p j := by
  have :=cast_nn (R:=R) i
  have a:=cast_nn (R:=R) j
  have b:=cast_nn (R:=R) p
  have :=mul_nonneg a b
  unfold price
  grind

include model
theorem assemble (hc:CompleteUnit R) (hk:1≤K)
    (choice:Geometry K d e D i) (u:Size K D p j)
    (roots:Roots (Stationary F) n x (fun i=>l (i+1)))
    (v:∀r,0<r → f r=F 0 r) (l₀:0<M) (h:1≤2^p*ε)
    (a:Listed f M (1+ε) (n+1) l) (w:Wide l (n+1) (p+4)) :
    ((n+1:Nat):R)≤price R i p j := by
  obtain ⟨r,Z,s,G,hr,b,z,eq,y,ub,cut,o,base⟩:=choose hc hk model roots
  have hz:0<Z:=by grind
  obtain ⟨t,ht,q,f₀,f₁⟩:=arrange u hz ub
  have endp:K*r≤Z^2:=by rw [eq];exact le_refl _
  have pk:0<K:=by grind
  have g:=costs (R:=R) i p j
  rcases decideSide (n:=n) model hc hk hr b z eq y cut choice with good|⟨d,k,v₀⟩
  · have low:=few model hc hk hr z ht (by rw [←eq];exact q) cut good o.ladder a v l₀ h u.nn f₀
    exact le_trans (join hc pk hz o endp a base w low ht f₁) g.2.1
  have low:=slow hc hk d endp ht f₀ hz k v₀ o base
  exact le_trans (join hc pk hz o endp a base w low ht f₁) g.2.2

#print axioms assemble

end Prism.Precision

import PrecisePool
import PreciseList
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
variable {f:R→R}

def Few (τ:Nat→R) (n:Nat) (K t B:R) :=
  ∀ m:Nat,m≤n → (∀i,i<m → K*τ i≤t^2) → (m:R)≤B

theorem floorCount (dp:0≤D) (u:t*D≤A) (s:x≤2*t) (s₀:0<x)
    (b:(N:R)≤1+10^12*x*D) (c:k≤100*N+p+862) :
    ((k+2:Nat):R) ≤ 10^15*A+(p:R)+1000 := by
  have h:=natCast_le_natCast_of_le (R:=R) _ _ c
  rw [Semiring.natCast_add,Semiring.natCast_add,Semiring.natCast_mul] at h
  rw [Semiring.natCast_add]
  have :=mul_le_mul_of_nonneg_right s dp
  have :=mul_nonneg (le_of_lt s₀) dp
  grind

variable [Euclidean R]
include model
theorem few (hc:CompleteUnit R) (hk:1≤K) (hr:0<r)
    (eq:2*(φ₁ r+φ₂ r)=3) (hp:0<t) (bound:32*t^2≤K*r)
    (cut:1024000*s=1) (good:Good s K D U ∨ Good s K D V)
    (lad:∀n,Ladder F n) (a:Listed f M (1+ε) (n+1) l)
    (v:∀r,0<r → f r=F 0 r) (l₀:0<M) (h:1≤2^p*ε)
    (dp:0≤D) (u:t*D≤A) : Few (fun i=>l (i+1)) n K t (10^15*A+(p:R)+1000) := by
  intro m q low
  have g:=mul_nonneg (le_of_lt hp) dp
  have nn:=cast_nn (R:=R) p
  match m with
  | 0 => rw [Semiring.natCast_zero];grind
  | 1 => rw [Semiring.natCast_one];grind
  | k+2 =>
    obtain ⟨δ,τ,d₀,d₁,o,gap⟩:=between (t:=t) (show 0<K by grind) a v q (low (k+1) (by omega))
    obtain ⟨x,o₀,o₁,w⟩:=rootCap hc d₀ d₁ hp
    have w₁:32*δ≤K*r:=by grind
    rcases good with i|i
    · obtain ⟨μ,ω,N,j,y,b⟩:=i x o₀
      exact floorCount dp u o₁ o₀ b (lowFromPoles model hc hk hr eq d₀ w₁ cut (Or.inl j) y w lad o l₀ h gap)
    obtain ⟨μ,ω,N,j,y,b⟩:=i x o₀
    exact floorCount dp u o₁ o₀ b (lowFromPoles model hc hk hr eq d₀ w₁ cut (Or.inr j) y w lad o l₀ h gap)
#print axioms few

end Prism.Precision

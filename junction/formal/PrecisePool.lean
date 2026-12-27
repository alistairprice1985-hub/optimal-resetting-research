import PrecisePoles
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

theorem rootCap (hc:CompleteUnit R) (h:0<δ) (w:δ≤t^2) (u:0<t) :
    ∃x,0<x ∧ x≤2*t ∧ (10*x)^2=400*δ := by
  obtain ⟨a,p,q⟩:=positiveRoot hc h
  have l:a≤t:=by
    by_cases j:t<a
    · have :=mul_pos (show 0<a-t by grind) (show 0<a+t by grind)
      grind
    grind
  exact ⟨2*a,by grind,by grind,by grind⟩

/-- Short or gapped on at least one side. The other spectrum can be arbitrary. -/
def Good [Euclidean R] (s K D:R) (U:R→YLow.Jet R) :=
  ∀t:R,0<t → ∃ μ ω n, Backdrop.Pool μ ω s K U ∧ Trunc μ (10*t) n ∧
    (n:R)≤1+10^12*t*D

variable [Euclidean R] {w₁:R→R}
variable {P:R→YLow.Jet R}

theorem short (hc:CompleteUnit R) (hk:1≤K) (h:1024000*s=1)
    (a:Load L K w₁ P) (l:L≤1) (o:0≤L) : Good s K L P:=by
  intro t v
  obtain ⟨μ,ω,n,i,j,z⟩:=compact hc hk h a l v
  exact ⟨μ,ω,n,i,j,by have :=mul_nonneg (le_of_lt v) o;grind⟩

theorem gapped (hc:CompleteUnit R) (hk:1≤K) (h:1024000*s=1)
    (a:Load L K w₁ P) (l:Allowed L K k) (w:¬Mode L (K⁻¹*s) w₁) :
    Good s K (1+(k:R)) P:=by
  intro t v
  obtain ⟨μ,ω,i,j⟩:=select hc hk h a l w
  obtain ⟨n,c,q⟩:=partition j hc (show (12800:R)≤200000 by grind) (le_refl _) v
  have r:1≤1+(k:R):=by have :=cast_nn (R:=R) k; grind
  have y:=Count.spectralCount (by grind) (by grind) r q
  exact ⟨μ,ω,n,i,c,by have :=mul_pos v (show 0<1+(k:R) by grind);grind⟩
#print axioms short
#print axioms gapped

end Prism.Precision

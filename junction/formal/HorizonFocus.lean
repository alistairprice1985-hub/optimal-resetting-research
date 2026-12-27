import HorizonAxis
import HorizonCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable [Euclidean R] {f : Map R} {q : Model R}

/-- Data at the crossing radius, independent of which reflector is
    chosen. Frequencies are scaled by the square root of contrast. -/
structure Focus (F : Table R) (n : Nat) (K Z r : R) (G : Plane R) : Prop where
  pm : 0<F 0 r
  ladder : ∀ j,Ladder F j
  path : Outer G F n K Z (F 0 r)
  tan : Tangent G Z (2^184)
  unit : 1≤4*G Z 0
  real : ∀ x,0<x → (F 0 r)^2*G x 0=Z^4*(Witness.segment K F 1 (x^2))^2

variable {R₀ : Plane R}

theorem focus (hc : CompleteUnit R) (hk : 0<K) (hr : 0<r) (hz : 0<Z) (eq : Z^2=K*r)
    (d : ∀ j,Ladder F j) (raw : Raw q (Z^2) n) (ref : Reference q (Z^2) (F 0 r))
    (v : ∀ b,0<b → Bridge.mean q (real (K*b))=real (F 0 b))
    (pm : 0<F 0 r) (l : F 0 r ≤ 2*r*(Bridge.jet F r).d) :
    ∃ G,Focus F n K Z r G := by
  obtain ⟨f,a⟩ := raw.path hk (d _) v
  have o := a.outer hk pm eq hz hr ref
  have u := a.normal hk pm eq hz l
  exact ⟨_,pm,d,o,o.tangent hc hz pm u,u,fun _ h => axis a hk pm eq h⟩

theorem Focus.anchor (c : Focus F n K Z r R₀) (p : 0<x) (e : R₀ Z 0 < R₀ x 0*2^j) :
    (F 0 r)^2 < 4*2^j*Z^4*(Witness.segment K F 1 (x^2))^2 := by
  have a := c.real x p
  have q := mul_lt_mul_of_pos_left e (square c.pm)
  have v := mul_le_mul_of_nonneg_left c.unit (sq_nonneg (a:=F 0 r))
  rw [show 4*2^j*Z^4*(Witness.segment K F 1 (x^2))^2=
    4*2^j*(Z^4*(Witness.segment K F 1 (x^2))^2) by grind,←a]
  grind

theorem Focus.count (c : Focus F n K Z r R₀) (hc : CompleteUnit R)
    (hk : 1≤K) (hz : 0<Z) (eq : Z^2=K*r) (ht : 0<t) (h : 4*t≤Z) (hr : 2*a=t)
    (ha : 200000≤A) (roots : Roots (Stationary F) n r τ)
    (up : 32*a^2*F 0 (K⁻¹*(32*a^2))≤K*r*F 0 r)
    (data : ∃ d,d≤11*N+72 ∧ Sheet (Witness.segment K F) (a^2)
      (2^(100*N+723)*F 0 (K⁻¹*(32*a^2))) d) :
    (n:R)*t≤A*(Z+t*(N:R)) := by
  have p : 0<a := by grind
  have y := square p
  have k : 0<K := by grind
  obtain ⟨i,j,u,v,u',v',e,b,w⟩ := splitList hc k roots hz p (by rw [eq]; exact le_refl _)
  have rj := c.path.series.interior hc k (c.ladder (j+1)) w.root w.scale w.pos (by omega)
  obtain ⟨top,l,x,nt,ax,xa,g⟩ := gate hc ht h hr c.tan (expCost R) w.band rj
  obtain ⟨k',high,low⟩ := stepCount hc ht hz
  rw [e]
  apply labels ht h ha low nt top
  obtain ⟨d,D,sh⟩ := data
  by_cases u : d<i
  · have r := segmentRoots b k
    have low : a^2≤x^2 := powWeak (le_of_lt p) ax 2
    have high2 : x^2≤9*a^2 := by
      have := powWeak (show 0≤x by grind) xa 2
      grind
    have small := sh.bound hc y (Witness.segmentLadder hk (c.ladder _)) (sh.nn y) u r low high2
    exact axisCount y hz c.pm (upperRatio ht hr hz high) (c.anchor (by grind) g)
      small (sh.nn y) (payment sh y eq up)
  omega

#print axioms Focus.count

end Horizon
end Prism

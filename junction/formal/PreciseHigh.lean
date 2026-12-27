import PreciseLow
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

variable [Euclidean R] {G:Plane R}

/-- The tangent disk controls any high-rate suffix. -/
theorem high (hc:CompleteUnit R) (hk:0<K) (hz:0<Z) (hu:0<u)
    (o:Focus F n K Z r G) (endp:K*r≤Z^2)
    (base:Roots (Stationary F) k r τ) (kn:k≤n)
    (lo:∀i,i<k → u^2≤K*τ i) : (k:R)*u≤600*Z := by
  by_cases z:k=0
  · rw [z,Semiring.natCast_zero];grind
  obtain ⟨x,s,h⟩:=scaledList hc hk base
  have q:Count.Band x k u Z:=by
    intro i j
    refine ⟨Count.ordered hu (h _ j) (by rw [s i j];exact lo _ j),
      Count.ordered (h _ j) hz ?_⟩
    rw [s i j]
    exact le_trans (mul_le_mul_of_nonneg_left (base.range i j).2 (le_of_lt hk)) endp
  have w:=q 0 (by omega)
  have e:=o.path.series.interior hc hk (o.ladder _) base s h kn
  have v:HighWitness x k Z 200 :=
    ⟨G,_,200,o.tan,e,expCost R,by rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200];exact le_refl _⟩
  have y:=Count.high hu (le_trans w.1 w.2) q (show (1:R)≤200 by grind) (v.bound hc hz q hu)
  have a:partialSum (fun _=>u) k≤partialSum x k:=Count.sum_mono (fun i j=>(q i j).1)
  rw [constSum] at a
  grind

theorem pay (w:1≤A^2*a) (ht:0<t)
    (p:Count.Pay τ k a (121*(A^2*D))) (z:∀i,i<k → τ i≤t) :
    (k:R) ≤ 121*A^4*D*t := by
  obtain ⟨f,b,l⟩:=p
  have g:partialSum (fun _=>a) k≤partialSum (fun i=>t*f i) k:=
    Count.sum_mono (fun i j=>le_trans (l i j).2
      (mul_le_mul_of_nonneg_right (z i j) (l i j).1))
  rw [constSum,Count.sum_scale] at g
  have j:=mul_le_mul_of_nonneg_left (le_trans g (mul_le_mul_of_nonneg_left b (le_of_lt ht)))
    (sq_nonneg (a:=A))
  have i:=mul_le_mul_of_nonneg_right w (cast_nn (R:=R) k)
  grind
#print axioms high
#print axioms pay

end Prism.Precision

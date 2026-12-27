import TailPayment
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


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

theorem tailWeighted (hc : CompleteUnit R) (hk : 0<K)
    (ap : 0<a) (aw : a≤w) (wz : w≤Z) (v : Focus F n K Z r G)
    (roots : Roots (Stationary F) n r τ)
    (band : Count.Band u n w Z) (sc : Count.Scaled τ u n K)
    (hi : (j:R)*a≤2*w)
    (bl : Count.Blaschke u n Z w (tailBits 105 j:R)) :
    2*a*(n:R)^2≤800000000*Z := by
  have wp : 0<w := by grind
  have h : HighWitness u n Z 200 := by
    have i := v.path.series.interior hc hk (v.ladder _) roots sc
      (fun i e => lt_of_lt_of_le wp (band i e).1) (Nat.le_refl _)
    exact ⟨G,_,200,v.tan,i,expCost R,by rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200]; exact le_refl _⟩
  have je := h.bound hc (by grind) band wp
  have top := Count.high wp wz band (by grind) je
  have jp : 1≤(tailBits 105 j:R) := by
    have h := Moments.cast_nn (R:=R) j
    change 1≤(((2100+1266+(2*j)*214:Nat):R))
    rw [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_mul,
      show ((2100+1266:Nat):R)=3366 from Semiring.natCast_eq_ofNat 3366,
      show ((214:Nat):R)=214 from Semiring.natCast_eq_ofNat 214,
      show ((2:Nat):R)=2 from Semiring.natCast_eq_ofNat 2]
    grind
  obtain ⟨y,hy,e⟩ := Count.low band jp bl
  have count := Count.weights (le_of_lt wp) (by grind)
    (fun i hi => ⟨lt_of_lt_of_le wp (band i hi).1,(e i hi).2⟩) top hy
  apply (mul_le_mul_iff_of_pos_left wp).mp
  have i := mul_le_mul_of_nonneg_right (stepCost ap aw hi) (show 0≤Z by grind)
  have j := mul_le_mul_of_nonneg_left count (le_of_lt ap)
  have := mul_pos wp (show 0<Z by grind)
  grind

theorem tailFourth (kp : 0<K) (ap : 0<a)
    (scale : 8*s*M*d*e=b*c) (cost : 0≤M*d*e)
    (low : 4*a^2=K*s) (hi : Z^2≤384*K) (pair : 2*a*(n:R)^2≤800000000*Z) :
    b*c*(n:R)^4≤10^25*(M*d*e) := by
  have v := powWeak (mul_nonneg (show 0≤2*a by grind) (sq_nonneg (a:=(n:R)))) pair 2
  have cap : s*(n:R)^4≤10^23 := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    have l := congrArg (fun t => t*(n:R)^4) low
    dsimp only at l
    grind
  have y := mul_le_mul_of_nonneg_right cap cost
  rw [←scale]
  grind

#print axioms tailWeighted
#print axioms tailFourth

end Horizon
end Prism

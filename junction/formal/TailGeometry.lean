import FixedPair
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

theorem tailCircle (ap : 0<a) (l : 2*a≤w) (δe : 4*δ=a)
    (d₁ : Count.Disk Z w w 0 r) (edge : rad Z x y ≤ r^2)
    (h : rad 0 b c ≤ δ^2) :
    a≤4*(C.mk x y+C.mk b c).re ∧
    mag (C.mk x y+C.mk b c)≤2*Z ∧
    mag (C.mk x y+C.mk b c)≤2*mag (C.mk x y) ∧
    δ^2≤sqn (C.mk x y) := by
  have e := d₁.radius
  have z := d₁.size
  have p : 0<δ := by grind
  have u := (rect p h).1
  have t := (rect (show 0<r by grind) edge)
  have x0 : 0<x := by grind
  have xp : δ≤mag (C.mk x y) := by
    apply sq_le (magNN _)
    rw [magRad]
    have := powWeak (le_of_lt p) (show δ≤x by grind) 2
    have := sq_nonneg (a:=y)
    unfold rad;grind
  have y0 : mag (C.mk b c)≤δ := by
    apply sq_le (le_of_lt p)
    rw [magRad];exact h
  have v : mag (C.mk x y)≤Z+r := by
    apply sq_le (by grind)
    rw [magRad]
    have := mul_le_mul_of_nonneg_left (show x≤Z+r by grind) (show 0≤Z by grind)
    unfold rad at edge ⊢
    grind
  have := magAdd (C.mk x y) (C.mk b c)
  exact ⟨show a≤4*(x+b) by grind,by grind,by grind,by
    unfold sqn;rw [←magSq];exact powWeak (le_of_lt p) xp 2⟩

theorem tailCirclePrice (ap : 0<a)
    (h : mag ξ≤2*mag u₀) (l : 0≤L)
    (price : mag (f (ξ*ξ))≤(256*mag ξ*mag ξ*(a^2)⁻¹)^k*L) :
    sqn (f (ξ*ξ))≤(2^(10*(k*2))*((a^2)⁻¹)^(k*2)*L^2)*(sqn u₀)^(k*2) := by
  have v := powWeak (magNN _) h 2
  have b : 0<(a^2)⁻¹ := inv_pos_iff.mpr (square ap)
  have t := mul_le_mul_of_nonneg_right v (le_of_lt b)
  have m := mul_nonneg (sq_nonneg (a:=mag ξ)) (le_of_lt b)
  have w : mag (f (ξ*ξ))≤(2^10*(a^2)⁻¹*sqn u₀)^k*L := by
    unfold sqn;rw [←magSq]
    exact le_trans price (mul_le_mul_of_nonneg_right (powWeak (by grind) (by grind) k) l)
  have z := powWeak (magNN _) w 2
  rw [magSq,Moments.pow_mul_base,Moments.pow_mul_exp,Moments.pow_mul_base,
      Moments.pow_mul_base,Moments.pow_mul_exp] at z
  exact le_trans z (by grind)

#print axioms tailCircle
#print axioms tailCirclePrice

end Horizon
end Prism

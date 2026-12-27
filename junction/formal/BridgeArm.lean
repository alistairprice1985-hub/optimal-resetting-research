import BridgeSum
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R]
structure Arm (R : Type) where
  μ : Nat → R
  mass : Nat → R
  jet : YLow.Jet R
  response : C R → C R

def Safe (u : Arm R) (z : C R) := ∀ i, 0 < mag (real (u.μ i)+z)

/-- The coefficients u.mass are the modal contributions at r. -/
structure Modes (r : R) (u : Arm R) : Prop where
  spectral : High.Mixture r u.μ u.mass u.jet
  value : ∀ z, Safe u z → ∃ f, Limit f (u.response z) ∧
    ∀ i, f i*(real (u.μ i)+z) = real ((u.μ i+r)*u.mass i)

variable {u : Arm R} {z' : C R}

theorem Modes.shifted (p : Modes r u) (hr : 0 < r) (s : Safe u z') :
    ∃ f, Limit f (u.response z') ∧
    ∀ i, mag (f i)*mag (real (u.μ i)+z') = (u.μ i+r)*u.mass i := by
  obtain ⟨f,t,e⟩ := p.value _ s
  refine ⟨f,t,?_⟩
  intro i
  have g := p.spectral.pole i
  rw [←magMul,e i,magReal (mul_nonneg (by grind) (p.spectral.mass i))]

theorem notReal (w : C R) (h : w.im ≠ 0) (u : Arm R) : Safe u w := by
  intro i
  have e := magSq (real (u.μ i)+w)
  change _ = (u.μ i+w.re)^2+(0+w.im)^2 at e
  have z := magNN (real (u.μ i)+w)
  have := sq_nonneg (a:=u.μ i+w.re)
  have nn : 0 < w.im^2 := by
    by_cases t : 0 < w.im
    · exact square t
    have := square (show 0 < -w.im by grind); grind
  by_cases q : mag (real (u.μ i)+w)=0
  · rw [q] at e; grind
  grind

theorem shiftSquare (a : R) (s : C R) :
    (mag (real a+s*s))^2 = (a+s.re^2-s.im^2)^2+(2*s.re*s.im)^2 := by
  rw [magSq]
  change (a+(s.re*s.re-s.im*s.im))^2+(0+(s.re*s.im+s.im*s.re))^2 = _
  grind

theorem Modes.half (p : Modes r u) (hr : 0 < r) (x : C R)
    (px : 0 < x.re) (bound : (mag x)^2 ≤ 9*r) :
    x.re^2*mag (u.response (x*x)) ≤ 9*r*u.jet.v := by
  have loc := fun i => High.halfFactor px (p.spectral.pole i) (magNN _)
    (magNN x) (magSq x) (shiftSquare (u.μ i) x) hr bound
  obtain ⟨f,l,e⟩ := p.shifted hr (show Safe u (x*x) from fun i => (loc i).1)
  apply l.bound (square px)
  intro n
  have m : ∀ i, x.re^2*mag (f i) ≤ 9*r*u.mass i := by
    intro i
    apply (mul_le_mul_iff_of_pos_right (loc i).1).mp
    rw [Semiring.mul_assoc (x.re^2) (mag (f i)),e i]
    have := mul_le_mul_of_nonneg_right (loc i).2 (p.spectral.mass i)
    grind
  have q := Count.sum_mono (n:=n) (x:=fun i => x.re^2*mag (f i))
    (y:=fun i => 9*r*u.mass i) (fun i _ => m i)
  rw [Count.sum_scale (fun i => mag (f i)),Count.sum_scale u.mass] at q
  exact le_trans q (mul_le_mul_of_nonneg_left (p.spectral.val.1 n) (by grind))

#print axioms Modes.half

end Bridge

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

/-- The original real comparison also controls the height at a quarter rate. -/
theorem quarterCompare (ap : 0<a) (_eq : 4*a^2=K*s)
    (ak : a^2=K*q) (az : a≤Z) (qp : 0<q)
    (axis : ∀ v,0<v → f (real (K*v))=real (m 0 v-Q))
    (bound : ∀ z : C R,2*a≤4*z.re → mag z≤2*Z →
      mag (f (z*z)) ≤ (256*mag z*mag z*((2*a)^2)⁻¹)^k*(m 0 s-Q)) :
    (m 0 q-Q)^2 ≤ 2^(12*k)*(m 0 s-Q)^2 := by
  have v : mag (real a)=a := magReal (le_of_lt ap)
  have y := bound (real a) (show 2*a≤4*a by grind) (by grind)
  have h : 256*a*a*((2*a)^2)⁻¹=2^6 := by
    have := Field.mul_inv_cancel (show (2*a)^2≠0 by have := square ap;grind)
    grind
  have e : real a*real a=real (K*q) := by apply Bridge.ext <;>simp<;>grind
  rw [v,h,e,axis q qp] at y
  have p := powWeak (magNN _) y 2
  rw [show mag (real (m 0 q-Q))^2=(m 0 q-Q)^2 by rw [magSq];simp;grind,
    Moments.pow_mul_base,Moments.pow_mul_exp,Moments.pow_mul_exp,
    show 6*(k*2)=12*k by omega] at p
  exact p

theorem tailUnit (kp : 0<K) (ap : 0<a) (ae : 4*a^2=K*s) (we : w^2=K*t)
    (δe : 4*δ=a) (sp : 0<s)
    (lp : 0<L) (large : s*L≤2*t^2*x) (id : K^2*y=(δ^2*x)^2) :
    L^2≤2^6*((a^2)⁻¹*w^2)^4*y ∧ 0<y := by
  let v := (a^2)⁻¹*w^2
  have rel : v*s=4*t := by
    have vv : a^2*v=w^2 := by
      unfold v;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by have:=square ap;grind),
        Semiring.one_mul]
    have j := congrArg (fun z=>v*z) ae
    dsimp only at j
    have u : K*(v*s)=K*(4*t) := by grind
    have e := congrArg (fun z=>K⁻¹*z) u
    dsimp only at e
    rw [←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul,
      ←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul] at e
    exact e
  have scaled : K*L≤8*v^2*(δ^2*x) := by
    apply (mul_le_mul_iff_of_pos_left sp).mp
    have u := mul_le_mul_of_nonneg_left large (le_of_lt kp)
    have t0 : 64*δ^2=K*s := by grind
    have t1 : 64*v^2*δ^2=4*t*K*v := by
      rw [show 64*v^2*δ^2=v*(v*(64*δ^2)) by grind,t0]
      have := congrArg (fun z=>v*K*z) rel
      dsimp only at this;grind
    have t2 : 8*v^2*(δ^2*x)*s=2*K*t^2*x := by
      have := congrArg (fun z=>z*x*s) t1
      have := congrArg (fun z=>t*K*x*z) rel
      dsimp only at *
      grind
    grind
  have z := powWeak (le_of_lt (mul_pos kp lp)) scaled 2
  have l : L^2≤2^6*v^4*y := by
    apply (mul_le_mul_iff_of_pos_left (square kp)).mp
    rw [show K^2*(2^6*v^4*y)=2^6*v^4*(K^2*y) by grind,id]
    grind
  refine ⟨l,?_⟩
  apply Classical.byContradiction
  intro h
  have := mul_nonneg (High.pow_nn (sq_nonneg (a:=v)) 2) (show 0≤-y by grind)
  have := square lp
  grind

#print axioms quarterCompare
#print axioms tailUnit

end Horizon
end Prism

import BackdropPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)

theorem lineBound (h : mag u≤4*x*t) (b : 0≤x) (p : 4*t≤A^9) (v : 0≤c) :
    Size A 9 (c*x) (real c*u) := by
  unfold Size
  rw [magMul,magReal v]
  have := mul_le_mul_of_nonneg_left p b
  have := mul_le_mul_of_nonneg_left (show mag u≤x*A^9 by grind) v
  grind

theorem rayBounds (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (q : Follows α β) (b : High.Sum (term β (2*mag (real K*u))) t)
    (m : ∀ i,0≤β i) (l : 0≤K) (a : 4*t≤A^9) :
    let f := ray hc p K
    let E := K*K*α 2
    Size A 9 (K*α 1) (f.d u) ∧ Size A 9 E (f.dd u) ∧
    ∃ v w, Size A 9 E v ∧ Size A 9 E w ∧
      f.d u=real (K*α 1)+u*v ∧ f.val u=real (α 0)+u*real (K*α 1)+u*u*w := by
  obtain ⟨x,y,z,d⟩ := master hc p q b m
  have t := mul_nonneg l l
  refine ⟨lineBound x (p.nn _) a l,lineBound y (p.nn _) a t,_,_,
    lineBound z (p.nn _) a t,lineBound d (p.nn _) a t,?_,?_⟩
  · unfold ray; dsimp only
    rw [expandOnce hc p.derived]
    simp only [Short.Taylor.delta,Semiring.natCast_succ,Semiring.natCast_zero]
    apply Bridge.ext <;> simp <;> grind
  unfold ray; dsimp only
  rw [expandOnce hc p,expandOnce hc p.offset]
  apply Bridge.ext <;> simp [Short.Taylor.shift] <;> grind

theorem diff (h : Size A n x u) (a : Size A n x q) (p : 2≤A) (l : 0≤x) :
    Size A (n+1) x (u-q) := by
  have b := mul_le_mul_of_nonneg_right p
    (mul_nonneg (High.pow_nn (show 0≤A by grind) n) l)
  have := magSub u q
  unfold Size at *
  rw [Semiring.pow_succ]
  grind

theorem remainder {x₀ e₀ b₀ : R} {v₀ v₁ v₂ w₁ w₂ : C R}
    (h : 2≤A) (p : Size A 2 1 u) (q₀ : Size A 2 1 q')
    (i : 0≤H)
    (j : Size A 9 H v₁) (k : Size A 9 H w₁)
    (l : Size A 9 H v₂) (m : Size A 9 H w₂)
    (f₁ : v'=real b₀+u*v₁) (f₂ : v₀=real b₀+q'*v₂)
    (g₁ : q=real x₀+u*real b₀+u*u*w₁) (g₂ : real e₀=real x₀+q'*real b₀+q'*q'*w₂) :
    Size A 12 H (v'-v₀) ∧ Size A 15 H (v₀*(u-q')-(q-real e₀)) := by
  constructor
  · rw [f₁,f₂,show real b₀+u*v₁-(real b₀+q'*v₂)=u*v₁-q'*v₂ by
      apply Bridge.ext <;> simp <;> grind]
    exact diff (p.wproduct j) (q₀.wproduct l) h i
  rw [f₂,g₁,g₂,show (real b₀+q'*v₂)*(u-q')-
      (real x₀+u*real b₀+u*u*w₁-(real x₀+q'*real b₀+q'*q'*w₂))=
    (u-q')*(q'*v₂)-(u*u*w₁-q'*q'*w₂) by apply Bridge.ext <;> simp <;> grind]
  exact diff ((diff p q₀ h zero_le_one).wproduct (q₀.wproduct l))
    (diff ((p.times p).wproduct k) ((q₀.times q₀).wproduct m) h i) h i
#print axioms rayBounds
end Backdrop
end Prism

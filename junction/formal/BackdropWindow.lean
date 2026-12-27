import BackdropCoeff
import PrismDiskPath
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

structure Window (T s A : R) (u : C R) : Prop where
  budget : 2^80≤A
  small : 1+4*mag u≤A^2
  range : mag u≤4*T
  ref : 1024000*s=1
  factor : ∀ μ : R,32*s≤μ → μ+s≤A^3*mag (real μ+u)

theorem windowSmall (h : 1≤t) (w : 1024000*s=1) (l : mag u≤13*s) :
    Window t s (2^80) u := by
  refine ⟨le_refl _,by grind,by grind,w,?_⟩
  intro μ v
  have a := (coordinates (real μ+u)).1.2
  simp only [addRe,realRe] at a
  have := (coordinates u).1.1
  grind

theorem windowLarge (h : 1≤Z) (v : Z^2=t) (p : 0<a) (w : 1024000*a^2=1)
    (l : a≤4*u.re) (k : mag u≤2*Z) : Window t (a^2) (2^80*(1+mag u)) (u*u) := by
  let B : R := 2^80*(1+mag u)
  have d := magNN u
  have y := sq_nonneg (a:=mag u)
  have e := YLow.product d d k k
  refine ⟨by grind,by rw [magMul]; grind,by rw [magMul]; grind,w,?_⟩
  intro μ m
  have ha := square p
  have z := DiskProof.powWeak (le_of_lt p) l 2
  let T := 1+(mag u)^2
  have ht : 0<T := by unfold T; grind
  obtain ⟨b,c⟩ := High.halfFactor (show 0<u.re by grind) (show 0<μ by grind)
    (magNN _) d (magSq u) (shiftSquare μ u) ht (by unfold T; grind)
  have r : 9*T*16384000≤B^3 := by
    have t₀ : 9*T*16384000≤B^2 := by unfold B T; grind
    exact le_trans t₀ (High.pow_mono (by unfold B; grind) (by omega))
  have n := mul_le_mul_of_nonneg_right r (le_of_lt b)
  have j : 1≤16384000*u.re^2 := by grind
  have x : 0≤μ+T := by grind
  have := mul_le_mul_of_nonneg_right j x
  change μ+a^2≤B^3*mag (real μ+u*u)
  have : a^2≤T := by unfold T; grind
  grind

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀
theorem growth (hc : CompleteUnit R) (k : 0<K) (hr : 0<r) (w : 1≤K*r)
    (j : 2*(φ₁ r+φ₂ r)=3) (h : Window (K*r) s A u) :
    4*(T (2*mag (real K⁻¹*u))).C.v≤A^9 ∧ (T (K⁻¹*mag u)).S.v≤A^9 := by
  obtain ⟨i,l,g,_,_⟩ := h
  have m := magNN u
  have a := (p₀.disk hc k hr w j m (by grind) i (by grind)).2.1
  refine ⟨?_,a⟩
  rw [magMul,magReal (le_of_lt (inv_pos_iff.mpr k)),show 2*(K⁻¹*mag u)=K⁻¹*(2*mag u) by grind]
  obtain ⟨s,hs,U',e₀,f,z,b₁⟩ := budgets k w (by grind : 0≤2*mag u) (by grind)
  have y := (p₀.through hc hr hs U' e₀ j f z (by grind) b₁).1
  have q := Count.product (show (0:R)≤4*2^68 by grind)
    (High.pow_nn (show 0≤1+2*(2*mag u) by grind) 4) (show 4*2^68≤A by grind)
    (Moments.pow_le (show 0<1+2*(2*mag u) by grind) (show 1+2*(2*mag u)≤A^2 by grind) 4)
  rw [Moments.pow_mul_exp] at q
  change _≤A*A^8 at q
  grind
#print axioms windowLarge
end Backdrop
end Prism

import LensRate
import LensArm
import OpticApply
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Lattice
def ideal (p : Nat → R) (m : Nat) (u z : C R) := z*(real 1+valP p m u)-real 1

/-- A normalized, integrated edge estimate, independent of which solution
    is used to produce it. H on the second edge is scaled by c. -/
def Accuracy (B d L c ε : R) (w : R → R) (p : Nat → R) (m : Nat) :=
  ∀ u z : C R, Region d u z → ∀ F G, Ode z B w L F G → F 0=real 1 → G L=real 0 →
    mag (real c*(real 0-G 0)-ideal p m u z)≤ε*mag z

theorem zeroIdeal (u z : C R) : ideal (fun _ => 0) 0 u z=z-real 1 := by
  unfold ideal;rw [valP];apply Bridge.ext <;>simp <;>grind

theorem idealBound (i : cost p m≤1) (k : Region d u z) : mag (ideal p m u z)≤3*mag z := by
  have o : mag u≤1 := by have := k.disk;grind
  have j := le_trans (Optical.size p m o) i
  have a := cnorm (show mag (real (1:R))≤1 by rw [magReal zero_le_one];exact le_refl _) j
  have b := cprod (le_refl (mag z)) a
  have l := magSub (z*(real 1+valP p m u)) (real 1)
  rw [magReal zero_le_one] at l
  have := k.control
  unfold ideal;grind

variable {E : R → R} {κ : R} {js : List (Tile R)}
theorem accuracy (hc : CompleteUnit R) (b : Ready E a h d κ L γ δ m n N)
    (g : Size p m n γ) (o : 0≤c) (x : c≤1) (y : c*D=1) (j : 0≤D)
    (d₀ : 0<d) (l : 2≤d*L) (e : 1≤B) (t₀ : 0≤s) (q : 0<k)
    (v₀ : V*(real 1+real d)=real d-real 1) (p₀ : valP p m V=real 0)
    (r : Certificate (synth a p m) N D (E (-2*(h*d))) t k js)
    (core : Fitted B s js w) (e₀ : 0≤δ)
    (phase : ∀ u z, Region d u z → ∃ W, mag W=E (-2*(h*d)*z.re) ∧
      (∀ J ∈ js,Phase J z W) ∧ 16*mag W^k≤1 ∧ 96*mag W^k+δ≤ε) :
    Accuracy B d (width js+s) c ε w p m := by
  intro u z i F G z₁ i₀ i₁
  obtain ⟨W,h₀,p₁,j₁,a₁⟩ := phase u z i
  have k₁ : κ≤z.re := le_trans b.k1 (by have := i.large;grind)
  have k₂ : mag z≤L := (mul_le_mul_iff_of_pos_left d₀).mp (le_trans i.high l)
  have d₁ : Density s (fun _ => B*1024) := ⟨regularC _,fun _ _ => by grind⟩
  have e₁ : 0<B := by grind
  obtain ⟨A,H,sol,A₀,H₀⟩ := neumann hc t₀ d₁ e₁ i.acc
  have d₂ := Certificate.disk hc b g k₁ k₂ i.forward v₀ p₀ h₀ j r q
    (by have := i.control;grind) j₁ core (fun _ _ _ => rfl) e₁ t₀ p₁ z₁ sol i₀ i₁ A₀ H₀
  have z₂ := cprod (show mag (real c)≤c by rw [magReal o];exact le_refl _) d₂
  unfold ideal
  rw [show ∀ v h:C R,real c*v-h=real c*(v-real D*h) by
    intros v h
    have := congrArg (fun t => t*h.re) y
    have := congrArg (fun t => t*h.im) y
    apply Bridge.ext <;>simp <;>grind]
  apply le_trans z₂
  have := mul_le_mul_of_nonneg_right x (mul_nonneg (magNN z) (High.pow_nn (magNN W) k))
  have := mul_le_mul_of_nonneg_right a₁ (magNN z)
  have := mul_le_mul_of_nonneg_right i.control.1 e₀
  have := congrArg (fun t => t*δ) y
  grind
#print axioms accuracy
end Optical.Lens

import FixedEndApply
import Lens
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Taper.End
open Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Lattice
variable {E : R → R} {κ T : R} {js : List (Tile R)} {N₀ : Nat}

theorem endAccuracy (hc : CompleteUnit R) (b : Ready E a h d κ L γ δ m n N)
    (g : Size p m n γ) (o : 0≤c) (x : c≤1) (y : c*D=1) (j : 0≤D)
    (d₀ : 0<d) (l : 2≤d*L) (e : 1≤B) (t₀ : 0≤s) (q : 0<k)
    (v₀ : V*(real 1+real d)=real d-real 1) (p₀ : valP p m V=real 0)
    (r : Certificate (synth a p m) N D (E (-2*(h*d))) t k js)
    (core : EndFitted B T s js w) (e₀ : 0≤δ) (tp : 1≤T)
    (phase : ∀ u z, Region d u z → ∃ W, mag W=E (-2*(h*d)*z.re) ∧
      (∀ J ∈ js,Phase J z W) ∧ 16*mag W^k≤1 ∧ 96*mag W^k+δ≤ε) :
    Accuracy B d (width js+s) c ε w p m := by
  intro u z i F G z₁ i₀ i₁
  obtain ⟨W,h₀,p₁,j₁,a₁⟩ := phase u z i
  have k₁ : κ≤z.re := le_trans b.k1 (by have := i.large;grind)
  have k₂ : mag z≤L := (mul_le_mul_iff_of_pos_left d₀).mp (le_trans i.high l)
  have d₁ : Density s (fun _ => T) := ⟨regularC _,fun _ _ => by grind⟩
  have e₁ : 0<B := by grind
  obtain ⟨A,H,sol,A₀,H₀⟩ := neumann hc t₀ d₁ e₁ i.acc
  have d₂ := Optical.Taper.End.disk hc b g k₁ k₂ i.forward v₀ p₀ h₀ j r q
    (by have := i.control;grind) j₁ core (fun _ _ _ => rfl) e₁ (by grind) t₀ p₁ z₁ sol i₀ i₁ A₀ H₀
  have z₂ := cprod (show mag (real c)≤c by rw [magReal o];exact le_refl _) d₂
  unfold Lens.ideal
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
theorem endInstall (b : Ready E a h d κ L γ δ m n N)
    (g : Size p m n γ) (o : 0≤c) (x : c≤1) (y : c*D=1)
    (l : 2≤d*L) (e : 1≤B) (q : 0<k)
    (v₀ : V*(real 1+real d)=real d-real 1) (p₀ : valP p m V=real 0)
    (r : Installed (synth a p m) N D (E (-2*(h*d))) t k B (X+1) K js)
    (core : EndFitted B T (X-width js) js w) (tp : 1≤T) (room : width js≤X)
    (e₀ : 0≤δ) (v : δ*2^(120*n)≤1) (long : 120*(n:R)≤(k:R)*h) :
    Accuracy B d X c (tolerance n) w p m := by
  have hc := r.arm.complete
  have q₀ : 0≤D := by have := r.plan.lower;grind
  have y₀ : 0≤X-width js := by grind
  suffices Accuracy B d (width js+(X-width js)) c (tolerance n) w p m by
    rw [show width js+(X-width js)=X by grind] at this;exact this
  apply endAccuracy hc b g o x y q₀ b.dp l e y₀ q v₀ p₀ r.certificate core e₀ tp
  intro u z i
  obtain ⟨F,f,j,w⟩ := phase (z:=z) hc b.exp (le_of_lt (mul_pos b.clock.pos b.dp)) (by have := i.large;grind)
  have a₀ : ((120*n:Nat):R)≤(k:R)*h := by
    rw [Semiring.natCast_mul,show ((120:Nat):R)=120 by grind];exact long
  have q₁ := attenuate b.exp i b.clock.pos a₀
  have o₁ := (dyadic (R:=R) n b.clock.npos).1
  refine ⟨F 0,w,fun J s => (r.certificate.clock J s).transfer hc b.exp
    (r.certificate.structureOK.2.length J s) f j,?_,?_⟩
  · rw [w];grind
  rw [w]
  have l₁ : 0<(2:R)^(120*n) := by
    have := High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le (120*n))
    rw [Semiring.pow_zero] at this;grind
  have d₁ : δ≤((2:R)^(120*n))⁻¹ := by
    apply (mul_le_mul_iff_of_pos_right l₁).mp
    rw [Field.inv_mul_cancel (show (2:R)^(120*n)≠0 by grind)]
    exact v
  unfold tolerance;grind

#print axioms endAccuracy
#print axioms endInstall
end Optical.Taper.End

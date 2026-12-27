import LensDecay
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
variable {E : R → R} {κ : R} {js : List (Tile R)} {N₀ : Nat}

theorem install (b : Ready E a h d κ L γ δ m n N)
    (g : Size p m n γ) (o : 0≤c) (x : c≤1) (y : c*D=1)
    (l : 2≤d*L) (e : 1≤B) (q : 0<k)
    (v₀ : V*(real 1+real d)=real d-real 1) (p₀ : valP p m V=real 0)
    (r : Installed (synth a p m) N D (E (-2*(h*d))) t k B X K js)
    (e₀ : 0≤δ) (v : δ*2^(120*n)≤1) (long : 120*(n:R)≤(k:R)*h) :
    Accuracy B d X c (tolerance n) (profile B js) p m := by
  have hc := r.arm.complete
  have q₀ : 0≤D := by have := r.plan.lower;grind
  have y₀ : 0≤X-width js := by have := r.space;grind
  suffices Accuracy B d (width js+(X-width js)) c (tolerance n) (profile B js) p m by
    rw [show width js+(X-width js)=X by grind] at this;exact this
  apply accuracy hc b g o x y q₀ b.dp l e y₀ q v₀ p₀ r.certificate r.fitted e₀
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

theorem Accuracy.vanish (a : Accuracy B d X c ε w p m)
    (h : ∀ u,valP p m u=real 0) :
    Accuracy B d X c ε w (fun _ => 0) 0 := by
  intro u z i F G r j k
  have v := a u z i F G r j k
  unfold ideal at v ⊢
  rw [h] at v
  exact v
#print axioms install
end Optical.Lens

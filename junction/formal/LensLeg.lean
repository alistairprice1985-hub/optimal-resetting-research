import LensSeries
import PrismCoefficients
import VolPath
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

structure Leg (a : R) (x : R → R) (f : Map R) : Prop where
  regular : ∀ n z, Germ n f z
  agree : ∀ t,0≤t → f (real t)=real (x t)
  near : ∀ z,16*mag z≤1 → 8*mag (f z-real a)≤a

theorem seriesLeg (c : CompleteUnit R) (p₀ : Short.Taylor.Entire p) (a : ∀ n,p (n+1)≤p n)
    (l : 16*mag z≤1) : 8*mag (Prism.extension c p₀ z-real (p 0))≤p 0 := by
  have i := (Prism.represents c p₀ z).tail
  rw [pow,show ∀ t:R,real t*real 1=real t by intro t;apply Bridge.ext <;>simp <;>grind] at i
  apply i.limit.bound (by grind : (0:R)<8)
  intro n
  have e (k : Nat) : mag (real (p (k+1))*pow z (k+1))=p (k+1)*(mag z)^(k+1) := by
    rw [magMul,magReal (p₀.nn _),magPow]
  have r : 8*partialSum (fun k => mag (real (p (k+1))*pow z (k+1))) n+
      p n*(mag z)^n ≤ p 0 := by
    induction n with
    | zero => rw [partialSum,Semiring.pow_zero];grind
    | succ n ih =>
      rw [partialSum,e,Semiring.pow_succ]
      have := mul_le_mul_of_nonneg_right (a n) (High.pow_nn (magNN z) n)
      have := mul_le_mul_of_nonneg_right l (mul_nonneg (p₀.nn (n+1)) (High.pow_nn (magNN z) n))
      have := mul_nonneg (mul_nonneg (p₀.nn (n+1)) (High.pow_nn (magNN z) n)) (magNN z)
      grind
  have := mul_nonneg (p₀.nn n) (High.pow_nn (magNN z) n)
  grind

variable {κ : Kernel L} {f₀ f₁ : R → R → R}
theorem leg (c : CompleteUnit R) (i : Inside L x)
    (l : L≤1) (u : ∀ t,Inside L t → κ.w t≤1)
    (s : Solves κ.op (mono n) f₀) (p : Solves κ.op (mono 0) f₁)
    (d : 1≤D) (e : ((n+1:Nat):R)*((n+2:Nat):R)=D) :
    ∃ f, Leg (mono n x) (fun t => f₀ t x) f := by
  let g := s.entire i
  refine ⟨Prism.extension c g,fun n z => Prism.extensionGerm _ _ _ _,?_,?_⟩
  · intro t h
    apply (Prism.represents c g (real t)).unique
    apply (Prism.realSum (s.represent c p i t h) (fun j => g.pos h j)).eq
    intro j;rw [Prism.realPower];unfold term
    apply Bridge.ext <;>simp <;>grind
  intro z h
  have v : Below L (κ.op.T (mono n)) (Short.Vol.scale 1 (mono n)) := by
    intro t y
    have := Prism.response u l (show 0<D by grind) e y
    have := mul_le_mul_of_nonneg_right d (κ.op.nn s.init s.positive t y)
    unfold Short.Vol.scale;grind
  apply seriesLeg c g _ h
  intro n
  have w := Prism.propagate s.init v n x i
  unfold Short.Vol.scale at w;rw [Semiring.one_mul] at w
  exact w
#print axioms leg
end Optical.Lens

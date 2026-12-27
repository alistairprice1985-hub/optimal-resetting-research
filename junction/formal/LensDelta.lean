import LensReport
import LensDecay
import TaperDelta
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

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

def direct (p : Nat → R) (m : Nat) (y x : R) :=
  x*(1+(valP p m (real y)).re)-1

theorem idealReal (p : Nat → R) (m : Nat) (y x : R) :
    ideal p m (real y) (real x)=real (direct p m y x) := by
  unfold ideal direct
  apply Bridge.ext <;>simp only [mulRe,mulIm,subRe,subIm,addRe,addIm,realRe,realIm,
    realVal] <;>grind

theorem bottomReal (y x s a : R) :
    bottom (real y) (real x) (real s) (real a)=real (Taper.bottom y x s a) := by
  unfold bottom base Taper.bottom Taper.base;apply Bridge.ext <;>simp <;>grind

theorem changeReal (x s v a i h k : R) :
    chartValue (real s) (real v) (real a) (real h) (real k)-
      chartValue (real s) (real v) (real a) (real i) (real x-real 1)=real (Taper.change x s v a i h k) := by
  unfold chartValue Taper.change Taper.poly;apply Bridge.ext <;>simp <;>grind

theorem divideReal {v₁ : C R} (i : 0<sqn (real b)) (e : v₁*real b=real c) :
    v₁=real (c*b⁻¹) := by
  have y : b≠0 := by intro k;rw [k] at i;unfold sqn at i;simp at i;grind
  apply Pole.cancel (q:=real b)
  · have m := magNN (real b)
    unfold sqn at i;rw [←magSq] at i
    by_cases x : mag (real b)=0
    · rw [x] at i;grind
    grind
  rw [e]
  have := congrArg (fun x => c*x) (Field.inv_mul_cancel y)
  apply Bridge.ext <;>simp <;>grind

structure Result (B d b c : R) (p : Nat → R) (m n : Nat)
    (T V W : R → YLow.Jet R) (ρ₁ ρ₂ : R → R) (F : Map R) : Prop where
  analytic : ∀ u,4*mag u≤1 → ∀ j,Germ j F u
  bound : ∀ u,4*mag u≤1 → mag (F u)*2^(100*n)≤1
  agree : ∀ y x r : R, 4*mag (real y)≤1 → x*(d*(1-y))=1+y → B*r=x^2-1 → 0≤r →
    F (real y)=real (Taper.error y x (T r).v (c⁻¹*(V r).v) (b⁻¹*c⁻¹*(W r).v)
      (direct p m y x) (r*ρ₁ r) (c*(r*ρ₂ r)))

theorem Output.result (v : Output B d b c (tolerance n) p m T₀ V₀ W₀ f g S)
    (i : 0<n) : Result B d b c p m n T₀ V₀ W₀ f g S := by
  refine ⟨fun _ h => (v.1 _ h).1,?_,?_⟩
  · intro u h
    exact le_trans (mul_le_mul_of_nonneg_right (v.1 u h).2
      (High.pow_nn (show (0:R)≤2 by grind) _)) (dyadic n i).2.2
  intro y x r j k l a
  obtain ⟨o,e⟩ := v.2 y x r j k l a
  rw [bottomReal] at o e
  rw [idealReal,changeReal] at e
  exact divideReal o e
#print axioms Output.result
end Optical.Lens

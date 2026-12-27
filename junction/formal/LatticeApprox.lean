import LatticeReady
import LatticeComplex
import LatticeContinuous
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

variable {E : R → R}
open Switch.BM

open Short.RI Short.Vol Correct.Barrier
variable {κ : R}

variable {F : R → C R} {σ G : R → R}

theorem Ready.test (c : Ready E a h d κ L γ ε m n N)
    (hc : CompleteUnit R) (g : Size p m n γ)
    (i : κ≤z.re) (j : mag z≤L)
    (f : u*(real 1+real d*z)=real d*z-real 1)
    (r : 0≤τ) (path : CP τ F (fun t => real (2*σ t)*z*F t))
    (q : Pr τ G σ) (o : ∀ t,0<t → t<τ → 0≤σ t) (e : G 0=0) (l : G τ=h*d)
    (y : F τ=real 1) (w : mag (F 0)=E (-2*(h*d)*z.re)) :
    mag (valP (synth a p m) (N+1) (F 0)-valP p m u)≤ε ∧
    ∀ v,v*(real 1+real d)=real d-real 1 → valP p m v=real 0 →
    mag (z*(real 1+valP (synth a p m) (N+1) (F 0))-
      (real 1+valP (synth a p m) (N+1) (real (E (-2*(h*d)))))-
      (z*(real 1+valP p m u)-real 1))≤ε := by
  obtain ⟨B,α,k,b,t,b₀,t₀,m₀,k₀,h₀⟩ := c.budget
  have b₁ := le_trans c.l1 b
  have p₀ := le_trans (le_of_lt c.kp) i
  have a₀ := pathSample hc c.clock.pos c.dp c.l1 t p₀ j r path q o e l y
  have a₁ := ideal (by
    rw [mulRe,realRe,realIm]
    have := mul_nonneg (le_of_lt c.dp) p₀
    grind) f
  have d₀ : mag (F 0)≤E (-2*(h*d)*κ) := by rw [w];exact c.lower i
  constructor
  · have pair := (diskSamples a₀ a₀).toPair c.clock b₁ a₁ a₁ zero_le_one
    have local₀ := (localError c.clock g m₀ pair).1
    have trunc₀ := (truncateError (u:=u) (v:=u) hc c.clock g k₀ c.unit d₀ d₀ zero_le_one
      (diskSamples a₀ a₀).dist h₀).1
    let A := err p m (delayMap a (F 0)) u
    rw [show ∀ a b:C R,a-b=A-(A-(a-b)) by intros;apply Bridge.ext <;>simp <;>grind]
    have := mul_le_mul_of_nonneg_right b₁ (le_of_lt b₀)
    unfold A
    exact le_trans (magSub _ _) (by grind)
  intro v v₁ v₂
  have t₁ : d≤B := by have := mul_le_mul_of_nonneg_left c.l1 (le_of_lt c.dp);grind
  have a₂ : Sample h B (real d) (real (E (-2*(h*d)))) := by
    rw [show -2*(h*d)= -2*h*d by grind]
    exact sampleReal c.exp c.clock.pos (le_of_lt c.dp) t₁
  have j₁ : mag (z-real 1)≤2*B*1 := by
    have := magSub z (real 1)
    rw [magReal zero_le_one] at this
    grind
  have v₃ := compare hc c.clock g m₀ k₀ c.unit d₀ c.anchor zero_le_one
    (diskSamples a₀ a₂) h₀ b₁ t₀ (le_of_lt b₀) j₁ a₁ (ideal (le_of_lt c.dp) v₁) v₂
  rw [Semiring.mul_one] at v₃
  exact v₃

/-- A single grid width and truncation threshold for the whole family,
    including its true endpoint at frequency one. -/
theorem approximation (hc : CompleteUnit R) (e : Exponential E) (m : Nat) (i : 0<n)
    (g : 0<γ) (u : 0<d) (l : 1≤L) (t : 0<ε) :
    ∃ h₀,0<h₀ ∧ ∀ h,0<h → h≤h₀ → ∀ a,(1+h)*a=1-h →
      ∃ J,∀ N,J≤N → Ready E a h d 1 L γ ε m n N :=
  enough hc e m i g u zero_lt_one (le_refl _) l t
#print axioms Ready.test
#print axioms Ready.interval
#print axioms approximation
#print axioms continuous
end Optical.Lattice

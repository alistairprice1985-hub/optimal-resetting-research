import LatticeCompare
import LatticeReal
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

variable {κ : R}
structure Ready (E : R → R) (a h d κ L γ ε : R) (m n N : Nat) : Prop where
  clock : Clock a h n
  dp : 0<d
  kp : 0<κ
  k1 : κ≤1
  l1 : 1≤L
  exp : Exponential E
  budget : ∃ B α k, L≤B ∧ d*L≤B ∧ 0<α ∧ 6*B*α≤ε ∧ Fine m h B γ α ∧
    Deep k (E (-2*(h*d)*κ)) h B γ α ∧ 2*k≤N

theorem enough (hc : CompleteUnit R) (e : Exponential E) (m : Nat) (i : 0<n)
    (g : 0<γ) (u : 0<d) (y : 0<κ) (j : κ≤1) (l : 1≤L) (t : 0<ε) :
    ∃ h₀,0<h₀ ∧ ∀ h,0<h → h≤h₀ → ∀ a,(1+h)*a=1-h →
      ∃ J,∀ N,J≤N → Ready E a h d κ L γ ε m n N := by
  let B := L+d*L
  have b : 1≤B := by have := mul_pos u (show 0<L by grind);unfold B;grind
  obtain ⟨α,r,v⟩ := shrink t (6*B)
  obtain ⟨s,p,w⟩ := fineEnough m n B γ r
  refine ⟨s,p,?_⟩
  intro h o x a q
  have z := decayStrict e (mul_pos (show 0<2*(h*d) by have := mul_pos o u;grind) y)
  rw [show -(2*(h*d)*κ)= -2*(h*d)*κ by grind] at z
  obtain ⟨k,z⟩ := deepEnough hc (le_of_lt (e.pos _)) z o b g r
  have := v α r (le_refl _)
  have := mul_pos u (show 0<L by grind)
  exact ⟨2*k,fun N f => ⟨⟨i,o,(w h o x).1,q⟩,u,y,j,l,e,B,α,k,by unfold B;grind,
    by unfold B;grind,r,by grind,(w h o x).2,z,f⟩⟩

theorem Ready.unit (c : Ready E a h d κ L γ ε m n N) : E (-2*(h*d)*κ)<1 := by
  have z := decayStrict c.exp (mul_pos (show 0<2*(h*d) by have := mul_pos c.clock.pos c.dp;grind) c.kp)
  rw [show -(2*(h*d)*κ)= -2*(h*d)*κ by grind] at z
  exact z

theorem Ready.lower (c : Ready E a h d κ L γ ε m n N) (i : κ≤x) :
    E (-2*(h*d)*x)≤E (-2*(h*d)*κ) := by
  have w := mul_nonneg (le_of_lt (mul_pos c.clock.pos c.dp)) (show 0≤x-κ by grind)
  have z := decayStep c.exp (2*(h*d)*κ) (2*(h*d)*(x-κ))
  rw [show -(2*(h*d)*κ+2*(h*d)*(x-κ))= -2*(h*d)*x by grind,
    show -(2*(h*d)*κ)= -2*(h*d)*κ by grind] at z
  have := mul_nonneg (le_of_lt (c.exp.pos (-2*(h*d)*x))) (show 0≤2*(h*d)*(x-κ) by grind)
  grind

theorem Ready.anchor (c : Ready E a h d κ L γ ε m n N) :
    mag (real (E (-2*(h*d))))≤E (-2*(h*d)*κ) := by
  rw [magReal (le_of_lt (c.exp.pos _))]
  have := c.lower c.k1
  rw [Semiring.mul_one] at this
  exact this

theorem Ready.interval (c : Ready E a h d κ L γ ε m n N)
    (hc : CompleteUnit R) (g : Size p m n γ)
    (y : v*(real 1+real d)=real d-real 1) (v₀ : valP p m v=real 0)
    (i : 1≤x) (j : x≤L)
    (f : u*(real 1+real d*real x)=real d*real x-real 1) :
    mag (real x*(real 1+valP (synth a p m) (N+1) (real (E (-2*(h*d)*x))))-
      (real 1+valP (synth a p m) (N+1) (real (E (-2*(h*d)))))-
      (real x*(real 1+valP p m u)-real 1))≤ε*(x-1) := by
  obtain ⟨B,α,k,b,l,t,w,o,q,r⟩ := c.budget
  have z : 1≤B := by grind
  have s := realSamples c.exp c.clock.pos c.dp i
    (le_trans (mul_le_mul_of_nonneg_left j (le_of_lt c.dp)) l)
  have h₁ : mag (real x-real 1)≤2*B*(x-1) := by
    rw [show real x-real 1=real (x-1) by apply Bridge.ext <;>simp <;>grind,magReal (by grind)]
    have := mul_le_mul_of_nonneg_right z (show 0≤x-1 by grind);grind
  exact compare hc c.clock g o q c.unit (by
    rw [magReal (le_of_lt (c.exp.pos _))];exact c.lower (le_trans c.k1 i))
    c.anchor (by grind) s r z w (le_of_lt t) h₁
    (ideal (by simp;have := mul_pos c.dp (show 0<x by grind);grind) f)
    (ideal (le_of_lt c.dp) y) v₀
#print axioms Ready.interval
end Optical.Lattice

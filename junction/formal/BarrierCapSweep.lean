import BarrierCapMirror
import BarrierCapPair
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {F G : Nat → R → R} {l : Nat → R}
theorem mirrorStep (hc : CompleteUnit R) (p : Pair F G) (x0 : 0<x) (xz : x≤z)
    (d : 0<s-2*z) (e : F 0 x=0)
    (m : ∀ t,x≤t → t≤z → ∀ u:R,u=1 ∨ u= -1 →
      2^n*u*F 1 t≤G 1 (s-2*t)) (a : A=1 ∨ A= -1) :
    2^(n+1)*A*F 0 z≤G 0 (s-2*z) := by
  obtain ⟨c,t,r,l⟩ := p.data 0
  refine mirror hc r l x0 xz d ?_ ?_
  · intro v i j
    have k := mul_le_mul_of_nonneg_left (m _ i j (-A) (by grind)) (le_of_lt t)
    rw [Semiring.pow_succ]
    grind
  rw [e,Semiring.mul_zero]
  exact p.pos _ _ (by grind)

theorem sweep (hc : CompleteUnit R) (p : Pair F G) (roots : Roots F (n+1) b l)
    (bottom : s≤3*l 0) (range : 0<s-2*b) :
    ∀ z, b≤z → 0<s-2*z → ∀ A : R,A=1 ∨ A= -1 → 2^(n+1)*A*F 0 z≤G 0 (s-2*z) := by
  induction n generalizing F G b l with
  | zero =>
    intro z lz hz A a
    obtain ⟨r,i⟩ := roots.range 0 (by omega)
    apply mirrorStep hc p r (le_trans i lz) hz (roots.zero (by omega)) _ a
    intro t j k u w
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact le_trans (p.bound _ _ (by grind) _ w) (p.down hc _ (by grind) (by grind))
  | succ n ih =>
    intro z lz hz A a
    let t := l (n+1)
    obtain ⟨r,i⟩ := roots.range (n+1) (by omega)
    have m : Roots F (n+1+1) t l := ⟨fun i j => ⟨(roots.range i j).1,
      roots.mono i (n+1) (by omega) (by omega)⟩,roots.mono,roots.vanish⟩
    obtain ⟨y,w,j⟩ := descend m (p.rolle hc) (by omega)
    have hh := ih p.shift w (by grind) (by unfold t;grind)
    apply mirrorStep hc p r (le_trans i lz) hz (roots.zero (by omega)) _ a
    exact fun u hu h=>hh u hu (by grind)
end BarrierCap

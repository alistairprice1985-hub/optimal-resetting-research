import Attainment
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}
open Mixture

/-- Weighted expected times from the triangular first-step recursion.
    prev is the time from the next state toward absorption. At a restart
    the continuation value is the unknown common mean M. -/
def steps (a r M prev : R) : List R → R
  | [] => 0
  | w::ws => if ws.isEmpty then w*((1+a*prev+r*M)*(r+a)⁻¹)
    else
      let v := (1+2*prev+r*M)*(2+r)⁻¹
      w*v + steps a r M v ws

theorem baseline {a : R} (ha : 0 < a) (M prev : R) (ws : List R) :
    steps a 0 M prev ws = duration a ws + prev*ws.sum := by
  have ho := zero_lt_one (R:=R)
  have ia := Field.inv_mul_cancel (show a ≠ 0 by grind)
  have i2 := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
  induction ws generalizing prev with
  | nil => simp only [steps,duration,List.sum_nil]; grind
  | cons w ws ih =>
    rw [steps,duration,List.sum_cons,show (0:R)+a=a by grind,show (2:R)+0=2 by grind]
    split
    · have h : ws = [] := by simpa using ‹ws.isEmpty = true›
      subst ws
      rw [List.sum_nil]
      grind
    · dsimp only
      rw [ih]
      grind

theorem race {a r : R} (ha : 0 < a) (hr : 0 < r) (M prev : R) (ws : List R) :
    let F := laplace a r (2*(2+r)⁻¹) ws
    r*steps a r M prev ws = (1+r*M)*(ws.sum-F) + r*prev*F := by
  have ia := Field.inv_mul_cancel (show r+a ≠ 0 by grind)
  have i2 := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
  induction ws generalizing prev with
  | nil => simp only [steps,laplace,List.sum_nil]; grind
  | cons w ws ih =>
    dsimp only
    rw [steps,laplace,List.sum_cons]
    split
    · have h : ws = [] := by simpa using ‹ws.isEmpty = true›
      subst ws
      rw [List.sum_nil]
      grind
    · dsimp only
      rw [Semiring.left_distrib,ih]
      grind

/-- For all rates including zero the objective is the unique solution
    of the first-step equations for the given serial chain. -/
theorem uniqueMean {a r : R} (ha : 0 < a) (hr : 0 ≤ r) (xs ys : List R)
    (t M : R) (hn : (affine t xs ys).sum = 1)
    (hp : ∀ w ∈ affine t xs ys, 0 < w) :
    steps a r M 0 (affine t xs ys) = M ↔ M = objective a xs ys t r := by
  classical
  by_cases h : r = 0
  · subst r; rw [baseline ha]; simp [objective]; grind
  have pos : 0 < r := by grind
  have ho := zero_lt_one (R:=R)
  let ws := affine t xs ys
  let F := laplace a r (2*(2+r)⁻¹) ws
  have ne : ws ≠ [] := by
    intro z
    have hh : ws.sum = 1 := hn
    rw [z,List.sum_nil] at hh
    grind
  have fp : 0 < F := laplacePos ha pos (mul_pos (by grind) (invPos (by grind))) ne hp
  have iv := Field.inv_mul_cancel (show r*F ≠ 0 by have := mul_pos pos fp; grind)
  have ir := Field.inv_mul_cancel h
  have b : r*steps a r M 0 ws = (1+r*M)*(1-F) := by
    have j := race ha pos M 0 ws
    have norm : ws.sum = 1 := hn
    dsimp only at j
    rw [norm] at j
    unfold F
    grind
  simp only [objective,if_neg h,restartMean]
  change steps a r M 0 ws = M ↔ M = (1-F)*(r*F)⁻¹
  constructor
  · intro eq
    rw [eq] at b
    have g : M*(r*F) = 1-F := by grind
    rw [← g,Semiring.mul_assoc,show (r*F)*(r*F)⁻¹ = 1 by grind,Semiring.mul_one]
  · intro eq
    have g : M*(r*F) = 1-F := by rw [eq,Semiring.mul_assoc,iv,Semiring.mul_one]
    have z : r*steps a r M 0 ws = r*M := by grind
    have := congrArg (fun x => r⁻¹*x) z
    grind
#print axioms uniqueMean
end Upper

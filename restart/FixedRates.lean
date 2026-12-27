import FixedSites
import FixedDerivative
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {xs : List R}

def paddedList (n : Nat) (xs : List R) := xs.map chart ++ List.replicate (n-xs.length) (1:R)

theorem paddedNodes (u : ∀ i ∈ xs, 0 ≤ i) (k : xs.length ≤ n) :
    (paddedList n xs).length=n ∧ Nodes (paddedList n xs) := by
  constructor
  · simp only [paddedList,List.length_append,List.length_map,List.length_replicate]; omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact mapNodes u x h
    have j := List.mem_replicate.mp h; grind

theorem padding (n : Nat) (x : R) : roots (List.replicate n (1:R)) x=(1-x)^n := by
  induction n with
  | zero => rw [List.replicate_zero,roots,Semiring.pow_zero]
  | succ n ih =>
    rw [List.replicate_succ,roots,ih,Semiring.pow_succ]
    have := Field.mul_inv_cancel (show (1:R) ≠ 0 by grind)
    grind

theorem paddedEq (u : ∀ i ∈ xs, 0 ≤ i) (k : xs.length ≤ n) (hr : 0 ≤ r) :
    chart r ∈ paddedList n xs ↔ r ∈ xs := by
  have h := (chartInfo hr).2.2
  rw [paddedList,List.mem_append,rootsMapped u hr,List.mem_replicate]; grind

def rateProd : List R → R → R
  | [],_ => 1
  | a::ts,r => (a-r)*rateProd ts r

theorem atNegOne (u : ∀ i ∈ xs, 0 ≤ i) : 0 < rateProd xs (-1) := by
  induction xs with
  | nil => exact zero_lt_one
  | cons a xs ih =>
    rw [rateProd]
    exact mul_pos (by have := u a (by simp); grind) (ih (fun x i => u x (by simp [i])))

theorem convertFactor (h : 0 ≤ a) (j : 0 ≤ r) :
    (1-(chart a)⁻¹*chart r)*(2+r)*(a+1)=a-r := by
  have t : (chart a)⁻¹*(1+a)=2+a := by
    have i := (chartInfo h).1
    have z := Field.inv_mul_cancel (show chart a ≠ 0 by have := chartInfo h; grind)
    have := congrArg (· * (chart a)⁻¹) i
    have := congrArg (· * (2+a)) z
    grind
  have u := (chartInfo j).1
  have := congrArg (· * (chart r*(2+r))) t
  have := congrArg (· * (2+a)) u
  grind

theorem factors (u : ∀ i ∈ xs, 0 ≤ i) (hr : 0 ≤ r) :
    roots (xs.map chart) (chart r)*(2+r)^xs.length*rateProd xs (-1)=rateProd xs r := by
  induction xs with
  | nil => rw [List.map_nil,List.length_nil,roots,rateProd,rateProd]; grind
  | cons a xs ih =>
    have l := convertFactor (u a (by simp)) hr
    have j := ih (fun i k => u i (by simp [k]))
    rw [List.map_cons,List.length_cons,roots,rateProd,rateProd,Semiring.pow_succ,←j]
    have := congrArg (·*(roots (xs.map chart) (chart r)*(2+r)^xs.length*rateProd xs (-1))) l
    grind

theorem rateEq (u : ∀ i ∈ xs, 0 ≤ i) (k : xs.length ≤ n) (hr : 0 ≤ r) :
    roots (paddedList n xs) (chart r)*(2+r)^n*rateProd xs (-1)=rateProd xs r := by
  have j : (1-chart r)^(n-xs.length)*(2+r)^(n-xs.length)=1 := by
    rw [←powerMul,show (1-chart r)*(2+r)=1 by have := (chartInfo hr).1; grind]
    exact Semiring.one_pow _
  have p : (2+r)^n = (2+r)^xs.length*(2+r)^(n-xs.length) := by
    rw [←Semiring.pow_add,show xs.length+(n-xs.length)=n by omega]
  rw [paddedList,concat,padding,p,←factors u hr]
  have := congrArg (·*(roots (xs.map chart) (chart r)*(2+r)^xs.length*rateProd xs (-1))) j
  grind

end Fixed

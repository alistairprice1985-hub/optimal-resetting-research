import Short
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Geo
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K L m a b x y u v H : R} {g : R → R}

/-- A primitive of 3 K min(m,Kt)^2, pinned to zero at the origin. -/
noncomputable def cap (K m t : R) : R :=
  open Classical in
  if K*t ≤ m then (K*t)^3 else 3*K*m^2*t-2*m^3

theorem stepCube (ha : 0 ≤ x) (ab : x ≤ y) :
    3*x^2*(y-x) ≤ y^3-x^3 := by
  have := mul_nonneg (sq_nonneg (a:=y-x)) (show 0 ≤ y+2*x by grind)
  grind

theorem reverseCube (ha : 0 ≤ x) (ab : x ≤ y) :
    y^3-x^3 ≤ 3*y^2*(y-x) := by
  have := mul_nonneg (sq_nonneg (a:=y-x)) (show 0 ≤ x+2*y by grind)
  grind

theorem capAt (ha : m ≤ K*a) : cap K m a = 3*K*m^2*a-2*m^3 := by
  unfold cap
  split
  · have e : K*a=m := by grind
    have := congrArg (fun t => m^2*t) e
    rw [e]
    grind
  · rfl

theorem capFrom (ha : K*a ≤ m) : cap K m a = (K*a)^3 := by
  unfold cap
  split <;> grind

theorem step (hk : 0 ≤ K) (ha : 0 ≤ a) (ab : a ≤ b)
    (hu : 0 ≤ u) (hu1 : u ≤ K*a) (hu2 : u ≤ m) :
    3*K*((b-a)*u^2) ≤ cap K m b - cap K m a := by
  have k := mul_nonneg hk ha
  have l := mul_le_mul_of_nonneg_left ab hk
  have sq (w : R) (h : u ≤ w) : 0 ≤ w^2-u^2 := by
    have := YLow.product hu hu h h
    grind
  by_cases d : m ≤ K*a
  · rw [capAt d,capAt (le_trans d l)]
    have := mul_nonneg (sq m hu2) (show 0 ≤ K*b-K*a by grind)
    grind
  have c : K*a ≤ m := by grind
  rw [capFrom c]
  by_cases e : K*b ≤ m
  · rw [capFrom e]
    have := stepCube k l
    have := mul_nonneg (sq (K*a) hu1) (show 0 ≤ K*b-K*a by grind)
    grind
  have f : m ≤ K*b := by grind
  rw [capAt f]
  have := stepCube k c
  have := mul_nonneg (sq (K*a) hu1) (show 0 ≤ m-K*a by grind)
  have := mul_nonneg (sq m hu2) (show 0 ≤ K*b-m by grind)
  grind

theorem reverseStep (hu : 0 ≤ u) (uv : u ≤ v) (inc : v-u ≤ K*(b-a)) :
    v^3-u^3 ≤ 3*K*((b-a)*v^2) := by
  have := reverseCube hu uv
  have := mul_le_mul_of_nonneg_left inc (sq_nonneg (a:=v))
  grind

#print axioms step
#print axioms reverseStep
end Short.Geo

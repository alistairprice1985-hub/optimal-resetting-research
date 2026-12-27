import FixedCritical
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {xs : List R} {z : Bool}

def knots (xs : List R) (z : Bool) :=
  (if z then [chart (0:R)] else []) ++ xs.map chart ++ xs.map chart

def orient (z : Bool) : R := if z then -1 else 1

def contact (xs : List R) (z : Bool) (x : R) := orient z * roots (knots xs z) x

def desired (xs : List R) (z : Bool) (r : R) := r ∈ xs ∨ (z=true ∧ r=0)

theorem knotsLength (xs : List R) (z : Bool) : (knots xs z).length = 2*xs.length+z.toNat := by
  cases z <;> simp [knots] <;> omega

theorem mapNodes (h : ∀ r ∈ xs, 0 ≤ r) : Nodes (xs.map chart) := by
  intro x l; obtain ⟨r,i,rfl⟩ := List.mem_map.mp l
  have k := chartInfo (h r i)
  exact ⟨k.2.1,le_of_lt k.2.2⟩

theorem knotsNodes (h : ∀ r ∈ xs, 0 ≤ r) (z : Bool) : Nodes (knots xs z) := by
  intro x l
  simp only [knots,List.mem_append] at l
  rcases l with (l|l)|l
  · cases z with
    | false => simp at l
    | true =>
      simp at l
      subst x
      have k := chartInfo (R:=R) (r:=0) (le_refl _)
      exact ⟨k.2.1,le_of_lt k.2.2⟩
  · exact mapNodes h x l
  exact mapNodes h x l

theorem concat (xs ys : List R) (x : R) :
    roots (xs++ys) x = roots xs x*roots ys x := by
  induction xs with
  | nil => rw [List.nil_append,roots]; grind
  | cons a xs ih => rw [List.cons_append,roots,roots,ih]; grind

theorem known (r : R) (pr : 0 ≤ r) : (chart r)⁻¹ ≤ 2 ∧ 0 < (chart r)⁻¹ :=
  let h := node (chartInfo pr).2.1
  ⟨h.2.2,h.2.1⟩

theorem chartZero : (chart (0:R))⁻¹ = 2 := by
  have e := (chartInfo (R:=R) (r:=0) (le_refl _)).1
  have k := Field.inv_mul_cancel (show chart (0:R) ≠ 0 by grind)
  grind

theorem contactPos (xs : List R) (z : Bool) (l : 1 ≤ 2*x) : 0 ≤ contact xs z x := by
  let v := roots (xs.map chart) x
  have g : 0 ≤ v*v := by
    by_cases s : 0 ≤ v
    · exact mul_nonneg s s
    have := mul_nonneg (show 0 ≤ -v by grind) (show 0 ≤ -v by grind); grind
  have := mul_nonneg (show 0 ≤ 2*x-1 by grind) g
  unfold v at *
  cases z <;> simp only [contact,orient,knots,concat,roots,if_true,Bool.false_eq_true,if_false,chartZero] <;> grind

theorem injective (p : 0 ≤ r) (q : 0 ≤ t) (h : chart r=chart t) : r=t := by
  have j := chartInfo p
  have k := chartInfo q
  rw [h] at j
  have := Minimal.cancel (show 1-chart t ≠ 0 by grind) (b:=r-t) (by grind)
  grind

theorem rootsMapped (h : ∀ r ∈ xs, 0 ≤ r) (q : 0 ≤ r) :
    chart r ∈ xs.map chart ↔ r ∈ xs := by
  constructor
  · intro l
    obtain ⟨a,i,j⟩ := List.mem_map.mp l
    rw [←injective (h a i) q j]; exact i
  · intro i; exact List.mem_map.mpr ⟨_,i,rfl⟩

theorem contactZero (h : ∀ r ∈ xs, 0 ≤ r) (z : Bool) (q : 0 ≤ r) :
    contact xs z (chart r)=0 ↔ desired xs z r := by
  have e : orient (R:=R) z ≠ 0 := by cases z <;> simp only [orient,if_true,Bool.false_eq_true,if_false] <;> grind
  have j : contact xs z (chart r) = 0 ↔ roots (knots xs z) (chart r)=0 :=
    ⟨Minimal.cancel e,fun k => by unfold contact; rw [k]; grind⟩
  rw [j,rootEq (knotsNodes h z),knots,List.mem_append,List.mem_append,rootsMapped h q]
  have u : chart r=chart 0 ↔ r=0 := ⟨injective q (le_refl _),fun h => by rw [h]⟩
  cases z <;> simp [u,desired] <;> grind

theorem terminal (h : ∀ r ∈ xs, 0 ≤ r) (z : Bool) : 0 < contact xs z 1 := by
  have m : (1:R) ∉ xs.map chart := by
    intro i; obtain ⟨r,p,k⟩ := List.mem_map.mp i
    have := (chartInfo (h r p)).2.2; grind
  have u : (1:R) ≠ chart 0 := by have := (chartInfo (R:=R) (r:=0) (le_refl _)).2.2; grind
  have direct : (1:R) ∉ knots xs z := by cases z <;> simp [knots,u,m]
  have nz : roots (knots xs z) 1 ≠ 0 := fun k => direct ((rootEq (knotsNodes h z) _).mp k)
  have p := contactPos xs z (x:=1) (by grind)
  unfold contact at *
  cases z <;> simp only [orient,if_true,Bool.false_eq_true,if_false] at * <;> grind

theorem powerMono (k : m ≤ n) : (3:R)^m ≤ 3^n := by
  induction k with
  | refl => exact le_refl _
  | step _ ih =>
    rw [Semiring.pow_succ]
    have := power3 (R:=R) m; grind

theorem contactBound (h : ∀ r ∈ xs, 0 ≤ r) (k : 2*xs.length+z.toNat ≤ n) :
    Bound n ((3:R)^n) (contact xs z) := by
  rw [←knotsLength] at k
  have v := pad (rootBound (knotsNodes h z)) k
  have l : -(1:R) ≤ orient z ∧ orient z ≤ (1:R) := by
    cases z <;> simp only [orient,if_true,Bool.false_eq_true,if_false] <;> grind
  exact mono (Universal.times v l.1 l.2) (by have := powerMono (R:=R) k; grind)

end Fixed

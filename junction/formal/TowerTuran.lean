import TowerShape
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d t r q : R}
theorem next (hp : 0≤r) (tp : 0≤t) (bp : 0≤b) (j : a*c≤b*b)
    (k : b*d≤c*c) (v : a*d≤b*c) (q : R) :
    ((t*b+r*a)*q)*((t*d+(r+2)*c)*q) ≤ ((t*c+(r+1)*b)*q)*((t*c+(r+1)*b)*q) := by
  have l := mul_le_mul_of_nonneg_left k (mul_nonneg tp tp)
  have m := mul_le_mul_of_nonneg_left v (mul_nonneg tp hp)
  have n := mul_le_mul_of_nonneg_left j (mul_nonneg hp (show 0≤r+2 by grind))
  have e : (t*b+r*a)*(t*d+(r+2)*c) ≤ (t*c+(r+1)*b)*(t*c+(r+1)*b) := by
    have := mul_nonneg bp bp
    grind
  have z : 0≤q*q := by
    by_cases p : 0≤q
    · exact mul_nonneg p p
    have := mul_nonneg (show 0≤-q by grind) (show 0≤-q by grind)
    grind
  have := mul_le_mul_of_nonneg_right e z
  grind

variable {F : Nat → R → R} {u : Nat → R} {δ x : R} {n k i : Nat}
def Turan (F : Nat → R → R) := ∀ i x,0<x → F i x*F (i+2) x≤F (i+1) x*F (i+1) x
theorem Turan.cross (h : Turan F) (s : Shape F n) (i : Nat) (xp : 0<x) :
    F i x*F (i+3) x≤F (i+1) x*F (i+2) x := by
  by_cases q : i+1≤n
  · have p := s.posAt q (le_of_lt xp)
    have a := mul_le_mul_of_nonneg_left (h (i+1) x xp) (s.nn i (le_of_lt xp))
    have b := mul_le_mul_of_nonneg_right (h i x xp) (s.nn (i+2) (le_of_lt xp))
    exact cancel p (by grind)
  rw [s.stop (i+3) (by omega),s.stop (i+1) (by omega)]
  grind

theorem Turan.push (h : Turan F) (s : Shape F n) (u : 0<t) (q : R) :
    Turan (line t q F) := by
  intro i x xp
  have a := s.nn i (le_of_lt xp)
  have b := h i x xp
  cases i with
  | zero =>
    have j := next (a:=0) (r:=0) (t:=x+t) (le_refl _) (by grind) a
      (by have := mul_nonneg a a;grind) b (by have := mul_nonneg a (s.nn 1 (le_of_lt xp));grind) q
    simp only [line,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ i =>
    have j := next (t:=x+t) (cast_nn (i+1)) (by grind) a (h i x xp) b (h.cross s i xp) q
    simp only [line,Semiring.natCast_succ] at j ⊢
    grind

theorem concave (hp : 0<δ) (hb : ∀ i,i<n → 0<u i) : Turan (jet u δ n) := by
  induction n with
  | zero =>
    intro i x _
    change one i x*one (i+2) x≤one (i+1) x*one (i+1) x
    simp only [one];grind
  | succ i ih =>
    have p : ∀ k,k<i → 0<u k := fun k l => hb k (by omega)
    exact (ih p).push (regular hp p) (hb i (by omega)) _
#print axioms concave
end Tower

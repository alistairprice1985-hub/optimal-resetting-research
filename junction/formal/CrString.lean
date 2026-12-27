import CrLaw
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}
variable {T : Type}

/-- A string pulled back to an invariant probability space. X is a moving
position and K the associated min-kernel. Input solve is pointwise. -/
structure StringData (R T E : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (Y m : R) where
  law : Law T R (fun _ => True)
  X : R → T → R
  xpos : ∀ y, Inside Y y → ∀ t, Inside 1 (X y t)
  move : ∀ y z d, Inside Y y → Inside Y z → y-d ≤ z → z ≤ y+d →
     ∀ t, X y t-d ≤ X z t ∧ X z t ≤ X y t+d
  okK : ∀ y, Inside Y y → ∀ x, Inside 1 x → law.ok (fun t => low x (X y t))
  pos : 0 < m
  A : R → Form R E
  B : E → E → R
  one : E
  change : ∀ y, (A y).B = B
  fixed : ∀ y, (A y).one = one
  val : E → T → R
  ok : ∀ v, law.ok (val v)
  unit : ∀ t, val one t = 1
  inner : ∀ v w, B v w = m * law.I (fun t => val v t * val w t)
  kernel : ∀ y, Inside Y y → ∀ v t, val ((A y).G v) t =
    m*law.I (fun u => low (X y t) (X y u)*val v u)
  f : R → R → E
  small : ∀ y r, Inside Y y → 0 ≤ r → ∀ t, Inside 1 (val (f y r) t)
  equation : ∀ y r, Inside Y y → 0 ≤ r → ∀ t,
    val (f y r) t + r*val ((A y).G (f y r)) t = 1

namespace StringData
variable (a : StringData R T E Y m) {y z d x b c : R} {v w : E}
def bounded (v : E) (b : R) := ∀ t, 0 ≤ a.val v t ∧ a.val v t ≤ b

theorem mass : a.B a.one a.one = m := by
  rw [a.inner]
  simp only [a.unit,a.law.value,Semiring.mul_one]

theorem weak (i : Inside Y y) (j : 0 ≤ r) : (a.A y).Satisfies r (a.f y r) := by
  intro v
  have sy := (a.A y).selfadjoint (a.f y r) v
  rw [sy,a.change,a.fixed,a.inner,a.inner,a.inner]
  have e := a.law.mul _ _ (a.ok v) (a.ok ((a.A y).G (a.f y r)))
  have u := a.law.mul _ _ (a.ok (a.f y r)) (a.ok v)
  have w := a.law.mul _ _ (a.law.constant r) e
  have eq : (fun t => a.val (a.f y r) t*a.val v t + r*(a.val v t*a.val ((a.A y).G (a.f y r)) t)) =
      (fun t => a.val a.one t * a.val v t) := by
    funext t
    have l := congrArg (· * a.val v t) (a.equation y r i j t)
    rw [a.unit]; grind
  rw [←eq,a.law.sum _ _ u w,a.law.factor _ _ e]
  grind

theorem image (i : Inside Y y) (h : a.bounded v b) :
    a.bounded ((a.A y).G v) (m*b) := by
  intro t
  have k := a.law.mul _ _ (a.okK y i _ (a.xpos y i t)) (a.ok v)
  have h' := a.law.bounds k (a:=0) (b:=b) (by
    intro u _
    have p := low_spec (a.xpos y i t).1 (a.xpos y i u).1 (a.xpos y i u).1 (a.xpos y i u).2
    obtain ⟨l,r⟩ := h u
    exact ⟨mul_nonneg p.nonnegative l,le_trans (mul_le_mul_of_nonneg_right p.leRight l) (by grind)⟩)
  rw [a.kernel y i]
  exact ⟨mul_nonneg (le_of_lt a.pos) h'.1,mul_le_mul_of_nonneg_left h'.2 (le_of_lt a.pos)⟩

theorem bound (i : Inside Y y) (h : a.bounded v b) (u : a.bounded w c) :
    0 ≤ a.B v ((a.A y).G w) ∧ a.B v ((a.A y).G w) ≤ m*m*b*c := by
  have k := a.law.mul _ _ (a.ok v) (a.ok ((a.A y).G w))
  have p := a.law.bounds k (a:=0) (b:=b*(m*c)) (by
    intro t _
    obtain ⟨l,r⟩ := h t
    obtain ⟨g,s⟩ := a.image i u t
    exact ⟨mul_nonneg l g,upper_product l g r s⟩)
  rw [a.inner]
  have := mul_le_mul_of_nonneg_left p.2 (le_of_lt a.pos)
  exact ⟨mul_nonneg (le_of_lt a.pos) p.1,by grind⟩

theorem move_image (i : Inside Y y) (j : Inside Y z) (l : y-d ≤ z) (u : z ≤ y+d)
    (h : a.bounded w c) (t : T) :
    -(m*(c*d)) ≤ a.val ((a.A z).G w) t-a.val ((a.A y).G w) t ∧
       a.val ((a.A z).G w) t-a.val ((a.A y).G w) t ≤ m*(c*d) := by
  have ky := a.law.mul _ _ (a.okK y i _ (a.xpos y i t)) (a.ok w)
  have kz := a.law.mul _ _ (a.okK z j _ (a.xpos z j t)) (a.ok w)
  have k := a.law.difference ky kz (a:=c*d) (by
    intro s _
    obtain ⟨p,q⟩ := a.move y z d i j l u t
    obtain ⟨g,r⟩ := a.move y z d i j l u s
    obtain ⟨v,b⟩ := low_move p q g r
    have := change_product (h s).1 (h s).2 v b
    grind)
  have := mul_le_mul_of_nonneg_left k.1 (le_of_lt a.pos)
  have := mul_le_mul_of_nonneg_left k.2 (le_of_lt a.pos)
  rw [a.kernel z j,a.kernel y i]; grind

theorem shift (i : Inside Y y) (j : Inside Y z) (l : y-d ≤ z) (u : z ≤ y+d)
    (hv : a.bounded v b) (hw : a.bounded w c) :
    -(m*m*b*c*d) ≤ a.B v ((a.A z).G w)-a.B v ((a.A y).G w) ∧
    a.B v ((a.A z).G w)-a.B v ((a.A y).G w) ≤ m*m*b*c*d := by
  have ky := a.law.mul _ _ (a.ok v) (a.ok ((a.A y).G w))
  have kz := a.law.mul _ _ (a.ok v) (a.ok ((a.A z).G w))
  have k := a.law.difference ky kz (a:=b*(m*(c*d))) (by
    intro t _
    obtain ⟨p,q⟩ := a.move_image i j l u hw t
    have := change_product (hv t).1 (hv t).2 p q
    grind)
  have := mul_le_mul_of_nonneg_left k.1 (le_of_lt a.pos)
  have := mul_le_mul_of_nonneg_left k.2 (le_of_lt a.pos)
  rw [a.inner,a.inner]; grind

def arc : Arc R E Y m :=
  ⟨a.A,a.B,a.one,a.f,a.change,a.fixed,a.pos,a.mass,
    fun _ _ i j => a.weak i j,a.bounded,
    fun t => by rw [a.unit]; grind,
    fun y r i j t => a.small y r i j t,
    fun _ _ _ i h => a.image i h,fun _ _ _ _ _ i h k => a.bound i h k,
    fun _ _ _ _ _ _ _ i j h k l u => a.shift i j l u h k⟩
#print axioms arc
end StringData
end Cr

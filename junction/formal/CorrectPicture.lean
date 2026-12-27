import CorrectLimit
import ShortCurve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
def den (T : R → Jet R) (y r : R) := 1-y*(T r).v
def num (G Y : R → Jet R) (B r : R) := r*(G r).v+B*(Y r).v
def num1 (G Y : R → Jet R) (B r : R) := (G r).v+r*(G r).d+B*(Y r).d
def num2 (G Y : R → Jet R) (B r : R) := 2*(G r).d+r*(G r).dd+B*(Y r).dd

/-- T=(A-A(0))/(kbm), B=1/(bm), G=W₀φ. The normalized objective is
T + num/Z. The common minimizing value in these coordinates is 1/y. -/
structure Picture (J Z T G Y : R → Jet R) (a b y B : R) : Prop where
  yp : 0 < y
  bp : 0 < B
  lo : 0 ≤ a
  lt : a < b
  jc : Curve J
  zc : Curve Z
  tc : Curve T
  gc : Curve G
  yc : Curve Y
  t0 : (T 0).v=0
  g0 : (G 0).v=1
  y0 : (Y 0).v=1
  yd : 0 ≤ (Y 0).d
  ydd : ∀ r, 0 ≤ r → r ≤ b → 0 ≤ (Y r).dd
  gp : ∀ r, 0 ≤ r → r ≤ b → 0 ≤ (G r).v
  zp : ∀ r, 0 ≤ r → 0 < (Z r).v
  globalMin : ∀ r, 0 ≤ r → 1 ≤ y*((T r).v+num G Y B r/(Z r).v)
  first : y*((T a).v+num G Y B a/(Z a).v)=1
  last : y*((T b).v+num G Y B b/(Z b).v)=1
  /-- An arbitrary smooth extension beyond a neighborhood of the contacts. -/
  extension : ∃ L, b<L ∧ ∀ r, 0 ≤ r → r<L →
    0 < den T y r ∧ (J r).v*den T y r=y*num G Y B r

theorem ratio {V W : R} (h : 0 < V) : V*(W/V)=W := by
  have k := Field.mul_inv_cancel (a:=V) (by grind)
  rw [Field.div_eq_mul_inv,show V*(W*V⁻¹)=W*(V*V⁻¹) by grind,k]
  grind

theorem jetEq {f g : R → R} (df : Short.D f g) (p : 0 ≤ r) (k : r<s)
    (eq : ∀ t, 0 ≤ t → t<s → f t=0) : g r=0 := by
  have w : Well f r := by
    refine ⟨p,s-r,by grind,?_⟩
    intro t l _ u
    rw [eq r p k,eq t l (by grind)]
    exact le_refl _
  have v : Well (fun x => (0:R)-f x) r := by
    refine ⟨p,s-r,by grind,?_⟩
    intro t l _ u
    dsimp only
    rw [eq r p k,eq t l (by grind)]
    exact le_refl _
  have i := (df.well w).1
  have j := (((Short.D.const 0).sub df).well v).1
  grind

namespace Picture
variable (m : Picture J Z T G Y a b y B)
include m

theorem dp (r : R) (l : 0 ≤ r) (u : r ≤ b) :
    0 < den T y r ∧ (J r).v*den T y r=y*num G Y B r := by
  obtain ⟨L,h,k⟩ := m.extension
  exact k r l (lt_of_le_of_lt u h)

theorem start : (J 0).v=y*B := by
  have w := (m.dp 0 (le_refl _) (le_trans m.lo (le_of_lt m.lt))).2
  rw [den,num,m.t0,m.y0] at w
  grind

theorem compare (r : R) (p : 0 ≤ r) :
    (Z r).v*den T y r ≤ y*num G Y B r ∧
    (y*((T r).v+num G Y B r/(Z r).v)=1 → (Z r).v*den T y r=y*num G Y B r) := by
  have h := m.zp r p
  have x : (Z r).v*(y*((T r).v+num G Y B r/(Z r).v)) =
      (Z r).v*y*(T r).v+y*num G Y B r := by
    have := congrArg (y * ·) (ratio (W:=num G Y B r) h)
    grind
  have := mul_le_mul_of_nonneg_left (m.globalMin r p) (le_of_lt h)
  unfold den
  constructor
  · grind
  intro e
  rw [e] at x
  grind

theorem contacts : Contacts J Z a b := by
  obtain ⟨L,h,k⟩ := m.extension
  have major (r : R) (p : 0 ≤ r) (q : r<L) : (Z r).v ≤ (J r).v := by
    apply (mul_le_mul_iff_of_pos_right (k r p q).1).mp
    rw [(k r p q).2]
    exact (m.compare r p).1
  have eq (r : R) (p : 0 ≤ r) (q : r<L)
      (e : y*((T r).v+num G Y B r/(Z r).v)=1) : (Z r).v=(J r).v := by
    apply le_antisymm (major r p q)
    apply (mul_le_mul_iff_of_pos_right (k r p q).1).mp
    rw [(k r p q).2,(m.compare r p).2 e]
    exact le_refl _
  have well (r : R) (p : 0 ≤ r) (q : r<L) (e : (Z r).v=(J r).v) :
      Well (fun t => (J t).v-(Z t).v) r := by
    refine ⟨p,L-r,by grind,?_⟩
    intro t l _ u
    have := major t l (by grind)
    grind
  have j := lt_trans m.lt h
  have p := le_trans m.lo (le_of_lt m.lt)
  have x := eq a m.lo j m.first
  have z := eq b p h m.last
  exact ⟨m.jc,m.zc,m.lo,m.lt,fun r l u => major r l (lt_of_le_of_lt u h),
    z,x,well a m.lo j x,well b p h z⟩
#print axioms contacts
end Picture
end Correct

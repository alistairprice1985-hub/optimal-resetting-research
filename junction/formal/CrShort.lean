import CrUniform
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}
variable {T : Type} {z : Params R} {y : R}

def len (z : Params R) := 3*z.a
def mass (z : Params R) := z.K*len z

structure Short (s : StringData R (Bool × T) E z.Y z.m) extends Split s z.a (mass z) where
  unif : Uniform law
  left : ∀ y t, s.X y (false,t) = z.a*unif.U t
  right : ∀ y t, s.X y (true,t) = z.a+len z*unif.U t

namespace Short
variable {s : StringData R (Bool × T) E z.Y z.m} (l : Short (z:=z) s)

theorem width (c : Cert z) : 0 < len z := by unfold len; have := c.a; grind

theorem point0 (c : Cert z) (i : Inside z.Y y) (t : T) :
    s.Z y (s.X y (false,t)) = z.a*(z.a*l.unif.b t)+mass z*(z.a*l.unif.U t) := by
  have u := l.parts _ (s.okK y i _ (s.xpos y i (false,t)))
  simp only [l.left,l.right] at u
  rw [StringData.Z,l.left,u,l.unif.withinZero _ c.a,l.unif.before _ _ c.a (width c)]

theorem point1 (c : Cert z) (i : Inside z.Y y) (t : T) :
    s.Z y (s.X y (true,t)) = z.a*(z.a*(1/2))+mass z*(z.a+len z*l.unif.b t) := by
  have u := l.parts _ (s.okK y i _ (s.xpos y i (true,t)))
  simp only [l.left,l.right] at u
  rw [StringData.Z,l.right,u,l.unif.after _ _ c.a (width c),l.unif.within _ _ (width c)]

theorem part0 (c : Cert z) (i : Inside z.Y y) :
    l.law.I (fun t => s.Z y (s.X y (false,t))) =
      z.a*(z.a*(1/3))+mass z*(z.a*(1/2)) := by
  simp only [l.point0 c i]
  have u := l.law.mul _ _ (l.law.constant z.a) l.unif.b_ok
  have v := l.law.mul _ _ (l.law.constant z.a) l.unif.reg
  rw [l.law.sum _ _ (l.law.mul _ _ (l.law.constant _) u)
      (l.law.mul _ _ (l.law.constant _) v),l.law.factor _ _ u,l.law.factor _ _ v,
      l.law.factor _ _ l.unif.b_ok,l.law.factor _ _ l.unif.reg,l.unif.b_integral,l.unif.mean]

theorem part1 (c : Cert z) (i : Inside z.Y y) :
    l.law.I (fun t => s.Z y (s.X y (true,t))) =
      z.a*(z.a*(1/2))+mass z*(z.a+len z*(1/3)) := by
  simp only [l.point1 c i]
  have u := l.law.mul _ _ (l.law.constant (len z)) l.unif.b_ok
  have v := l.law.add _ _ (l.law.constant z.a) u
  rw [l.law.sum _ _ (l.law.constant _) (l.law.mul _ _ (l.law.constant _) v),
    l.law.value,l.law.factor _ _ v,l.law.sum _ _ (l.law.constant _) u,l.law.value,
    l.law.factor _ _ l.unif.b_ok,l.unif.b_integral]

theorem algebra (c : Cert z) : z.a*(z.a*(z.a*(1/3))+mass z*(z.a*(1/2)))+
      mass z*(z.a*(z.a*(1/2))+mass z*(z.a+len z*(1/3))) = z.m*z.p := by
  have e2 : (2:R)*(1/2) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have e3 : (3:R)*(1/3) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have hm : z.m = z.a+mass z := c.mdef
  have hl : z.L-z.a = len z := by rw [c.L,len]; grind
  have h : 3*z.m*z.p = z.m^3-(z.m-z.a)^3+z.K^2*(z.L-z.a)^3 := by
    let v := z.m^3-(z.m-z.a)^3+z.K^2*(z.L-z.a)^3
    have g := Field.mul_inv_cancel (show 3*z.m ≠ 0 by have := c.m; grind)
    rw [c.slope,Field.div_eq_mul_inv]
    change 3*z.m*(v*(3*z.m)⁻¹) = v
    have := congrArg (· * v) g
    grind
  rw [hm,hl] at h
  rw [hm]
  unfold mass at *
  have := congrArg (· * (z.a^3 + z.K^2*(len z)^3)) e3
  have := congrArg (· * (3*z.a^2*z.K*len z)) e2
  grind

include l
theorem first (c : Cert z) (i : Inside z.Y y) : s.moment y = z.p := by
  have e := l.parts _ (s.zok i)
  rw [l.part0 c i,l.part1 c i,algebra c] at e
  change z.m*s.moment y = _ at e
  apply le_antisymm
  · exact (mul_le_mul_iff_of_pos_left c.m).mp (by rw [e]; exact le_refl _)
  · exact (mul_le_mul_iff_of_pos_left c.m).mp (by rw [e]; exact le_refl _)

theorem unchanged (y : R) : s.higher y = s.higher 0 := by
  have w : s.X y = s.X 0 := by
    funext t
    rcases t with ⟨b,t⟩
    cases b
    · rw [l.left,l.left]
    · rw [l.right,l.right]
  unfold StringData.higher StringData.Z
  rw [w]

theorem loc (c : Cert z) (y : R) (t : Bool × T) : Inside z.L (s.X y t) := by
  rcases t with ⟨b,t⟩
  have p := c.a
  have q := l.unif.in01 t
  have := mul_nonneg (le_of_lt p) q.1
  have := mul_le_mul_of_nonneg_left q.2 (le_of_lt p)
  cases b
  · rw [l.left,c.L]
    constructor <;> grind
  · rw [l.right,c.L,len]
    constructor <;> grind

theorem data (c : Cert z) : ShortData z (s.higher 0) := by
  have i : Inside z.Y 0 := ⟨le_refl _, le_of_lt c.ypos⟩
  refine ⟨s.Z 0,?_,?_⟩
  · rw [←l.first c i]
    exact s.law.moments (s.X 0) (s.Z 0) (s.zok i) (fun t _ => l.loc c 0 t)
  · intro x hx
    have u := s.okK 0 i x ⟨hx.1,le_trans hx.2 (le_of_lt c.length)⟩
    exact ⟨_,minAvg s.law (s.X 0) hx.1 (fun t _ => ⟨(l.loc c _ t).1,l.loc c _ t⟩) u,rfl⟩

#print axioms data
end Short
end Cr

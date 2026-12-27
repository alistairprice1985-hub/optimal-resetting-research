import InverseArmFlat
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
def ramp (t x : R) := 1-t⁻¹*x

def Quadratic (l : Integral R n) :=
  ∀ t, 0 < t → t ≤ n → 3*l.A 0 t (fun x => x*x)=t^3

namespace Integral
variable (m : Integral R n)

theorem rampOk (t : R) : m.ok (ramp t) :=
  m.subOk (m.constant 1) (m.mul _ _ (m.constant t⁻¹) m.line)

theorem rampMoment (h : Quadratic m) (tp : 0 < t) (tu : t ≤ n) :
    3*m.A 0 t (fun x => ramp t x*ramp t x) = t := by
  have p := le_of_lt tp
  have a := m.mul _ _ (m.rampOk t) (m.rampOk t)
  have b := m.mul _ _ m.line m.line
  have c := m.mul _ _ (m.constant (-2*t⁻¹)) m.line
  have d := m.mul _ _ (m.constant (t⁻¹*t⁻¹)) b
  rw [m.eq a (m.add _ _ (m.constant 1) (m.add _ _ c d)) (le_refl _) p tu
    (by intro x _ _; unfold ramp; grind),
    m.sum _ _ _ _ (le_refl _) p tu (m.constant _) (m.add _ _ c d),
    m.unit _ _ _ (le_refl _) p tu,
    m.sum _ _ _ _ (le_refl _) p tu c d,
    m.scale _ _ _ _ (le_refl _) p tu m.line,
    m.scale _ _ _ _ (le_refl _) p tu b]
  have := congrArg ((t⁻¹*t⁻¹)*·) (h t tp tu)
  have := congrArg (t⁻¹*·) (m.linear 0 t (le_refl _) p tu)
  have e := Field.inv_mul_cancel (show t ≠ 0 by grind)
  have := congrArg (fun q => t*q^2) e
  have := congrArg (t*·) e
  grind
end Integral

theorem rampOrder (tp : 0 < t) (tu : t ≤ n) (xl : 0 ≤ x) (xu : x ≤ t) :
    0 ≤ ramp t x ∧ ramp t x ≤ ramp n x := by
  have np := lt_of_lt_of_le tp tu
  have h := Field.inv_mul_cancel (show t ≠ 0 by grind)
  have j := Field.inv_mul_cancel (show n ≠ 0 by grind)
  have := mul_le_mul_of_nonneg_left xu (le_of_lt (inv_pos_iff.mpr tp))
  have := mul_le_mul_of_nonneg_left tu (le_of_lt (inv_pos_iff.mpr np))
  have v : n⁻¹ ≤ t⁻¹ := by apply (mul_le_mul_iff_of_pos_right tp).mp; grind
  have := mul_le_mul_of_nonneg_right v xl
  unfold ramp; grind

def amount (l : Integral R n) (β : R → R) (t : R) :=
  l.A 0 t (fun x => β x*(ramp t x*ramp t x))

def slack (K : R) (β : R → R) (t x : R) :=
  (K*β x-1)*(ramp t x*ramp t x)

theorem slackOk (m : Integral R n) (h : m.ok β) (K t : R) : m.ok (slack K β t) :=
  m.mul _ _ (m.subOk (m.mul _ _ (m.constant K) h) (m.constant _))
    (m.mul _ _ (m.rampOk t) (m.rampOk t))

theorem slackMass (m : Integral R n) (h : m.ok β) (K : R) (p : Quadratic m) (tp : 0<t)
    (tu : t ≤ n) : 3*m.A 0 t (slack K β t) = 3*K*amount m β t-t := by
  have a := m.mul _ _ (m.rampOk t) (m.rampOk t)
  have b := m.mul _ _ h a
  have c := m.mul _ _ (m.constant K) b
  have j := le_of_lt tp
  rw [m.eq (slackOk m h K t) (m.subOk c a) (le_refl _) j tu
    (by intro x _ _; unfold slack; grind),
    m.minus c a (le_refl _) j tu,
    m.scale _ _ _ _ (le_refl _) j tu b]
  have := m.rampMoment p tp tu
  unfold amount; grind

theorem rampGain (m : Integral R n) (h : m.ok β)
    (cap : ∀ x, Within n x → 1 ≤ K*β x) (p : Quadratic m) (tp : 0<t)
    (tu : t ≤ n) : n-t ≤ 3*K*(amount m β n-amount m β t) := by
  have np := lt_of_lt_of_le tp tu
  have a := slackOk m h K t
  have b := slackOk m h K n
  have v := m.mono 0 t _ _ (le_refl _) (le_of_lt tp) tu a b (by
    intro x xl xu
    obtain ⟨z,w⟩ := rampOrder tp tu xl xu
    have s := mul_nonneg (show 0 ≤ ramp n x-ramp t x by grind)
      (show 0 ≤ ramp n x+ramp t x by grind)
    have k := cap x ⟨xl,le_trans xu tu⟩
    have := mul_nonneg (show 0 ≤ K*β x-1 by grind)
      (show 0 ≤ ramp n x*ramp n x-ramp t x*ramp t x by grind)
    unfold slack; grind)
  have u := m.nonneg b (le_of_lt tp) tu (le_refl _) (by
    intro x xl xu
    have k := cap x ⟨le_trans (le_of_lt tp) xl,xu⟩
    exact mul_nonneg (show 0 ≤ K*β x-1 by grind) (by have := sq_nonneg (a:=ramp n x); grind))
  have := m.piece 0 t n _ (le_refl _) (le_of_lt tp) tu (le_refl _) b
  have := slackMass m h K p tp tu
  have := slackMass m h K p np (le_refl _)
  grind

#print axioms rampGain
end InverseArm

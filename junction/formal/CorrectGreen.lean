import RegModel
import CorrectBridge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Green
variable {V : Type} {r k : R}
namespace GreenArm
variable (m : Arm V R)
def normalize (r : R) : Jet R :=
  ⟨m.rho r*m.mass⁻¹,-m.loss r*m.mass⁻¹,2*m.energy r*m.mass⁻¹⟩
def Resolvent (r : R) := ∃ t, ∀ x, m.A t x + r*m.B t x=m.A (m.g 0) x

theorem cross (pr : 0 ≤ r) (h : Resolvent m r) :
    m.energy 0 - r*(m.C^3*m.mass) ≤ m.B (m.f r) (m.g 0) ∧
    m.B (m.f r) (m.g 0) ≤ m.energy 0 := by
  by_cases q : r=0
  · subst r; unfold Arm.energy;grind
  have rp : 0 < r := by grind
  obtain ⟨t,u⟩ := h
  have a := u (m.f r)
  have b := m.base r pr t
  rw [m.a.sym (m.f r) t,m.b.sym (m.f r) t] at b
  have e := u (m.f 0)
  have j := m.base r pr (m.g 0)
  rw [m.a.sym (m.f r) (m.g 0),m.a.sym (m.f 0) (m.g 0)] at j
  rw [m.a.sym t (m.f 0),m.b.sym t (m.f 0)] at e
  have v : m.B (m.f r) (m.g 0)=m.B (m.f 0) t := by
    exact le_antisymm (YLow.cancel rp (by grind)) (YLow.cancel rp (by grind))
  have k := m.next 0 (le_refl _) t
  have l := m.next 0 (le_refl _) (m.g 0)
  have n := u (m.g 0)
  have o := u t
  rw [m.a.sym t (m.g 0),m.b.sym t (m.g 0)] at n
  have p := m.a.quad (m.g 0) t 1 (-1)
  have d := m.b.quad (m.g 0) t 1 (-1)
  have z := mul_nonneg pr (m.b.nonneg t)
  have y := mul_le_mul_of_nonneg_left (m.boundedG (r:=0) (le_refl _)) pr
  have x := mul_nonneg pr d
  unfold Arm.energy
  grind

theorem arm (mp : 0<m.mass) (lp : 0<m.loss 0) :
    ShortArm (normalize m) (m.loss 0*m.mass⁻¹) := by
  have a := inv_pos_iff.mpr mp
  have j := Field.mul_inv_cancel (a:=m.mass) (by grind)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,j,by unfold normalize;dsimp;grind,mul_pos lp a⟩
  · simpa only [Arm.X,normalize,Semiring.mul_zero,Semiring.add_zero] using
      (m.smooth.diff.mul (Short.D.const m.mass⁻¹))
  · simpa only [Arm.X,normalize,Semiring.mul_zero,Semiring.add_zero] using
      (m.smooth.twice.mul (Short.D.const m.mass⁻¹))
  intro r hr
  have ⟨b,c,d,e⟩ := m.tail hr
  change 0 ≤ m.rho r at b
  change 0 ≤ -(-m.loss r) at c
  change 0 ≤ 2*m.energy r at d
  change 2*(-m.loss r)^2 ≤ m.rho r*(2*m.energy r) at e
  have := mul_le_mul_of_nonneg_right e (sq_nonneg (a:=m.mass⁻¹))
  have := mul_nonneg c (le_of_lt a)
  exact ⟨mul_nonneg b (le_of_lt a),by dsimp [normalize]; grind,mul_nonneg d (le_of_lt a),
    by dsimp [normalize];grind⟩

theorem compare (hc : CompleteUnit R) (mp : 0<m.mass) (lp : 0<m.loss 0)
    (pr : 0 ≤ r) (h : Resolvent m r) :
    let p := m.loss 0*m.mass⁻¹
    let q := m.energy 0*m.mass⁻¹
    let f := (normalize m r).v
    f ≤ 1 ∧ 1-p*r ≤ f ∧ 1-p*r+q*r^2-m.C^3*r^3 ≤ f ∧ f ≤ 1-p*r+q*r^2 := by
  have j := arm m mp lp
  have ⟨a,b⟩ := j.jensen hc pr
  have t := mul_le_mul_of_nonneg_left b (mul_nonneg (le_of_lt j.hp) pr)
  refine ⟨b,by grind,?_⟩
  obtain ⟨l,u⟩ := cross m pr h
  have v := mul_nonneg (sq_nonneg (a:=r)) (le_of_lt (inv_pos_iff.mpr mp))
  have := mul_le_mul_of_nonneg_left l v
  have := mul_le_mul_of_nonneg_left u v
  have z := congrArg (fun x => x*m.mass⁻¹) (m.expandRho (r:=0) (le_refl _) pr)
  dsimp only at z
  have e : m.rho 0=m.mass := rfl
  rw [e] at z
  have y := Field.mul_inv_cancel (a:=m.mass) (by grind)
  have o : r^3*m.C^3*(m.mass*m.mass⁻¹)=r^3*m.C^3 := by rw [y,Semiring.mul_one]
  dsimp only [normalize]
  grind

open Short.RI
variable {w : R → R} {L K : R} {p : Segment w L K} (d : Solver p)
theorem resolves (hr : 0 ≤ r) : Resolvent d.model r := by
  refine ⟨d.get r (d.model.g 0),fun x => ?_⟩
  exact p.weak _ _ (d.equation r hr _) x
theorem mp : 0 < d.model.mass := by rw [d.atZero];exact p.massPositive
theorem lp : 0 < d.model.loss 0 := by
  obtain ⟨_,_,m,n⟩ := d.geometry
  have j := Geo.lower p.complete m n
  have a := mp d
  have b := mul_pos (mul_pos a a) a
  apply (mul_lt_mul_iff_of_pos_left (show 0<3*K by have := p.bound;grind)).mp
  grind
theorem regulated : ShortArm (normalize d.model) (d.model.loss 0*d.model.mass⁻¹) :=
  arm d.model (mp d) (lp d)

#print axioms regulated
#print axioms resolves
#print axioms compare
end GreenArm
end Correct

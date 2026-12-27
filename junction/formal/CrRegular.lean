import CrArc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}

theorem continuous {f : R → R → R}
    (b : ∀ y r, Inside Y y → 0 ≤ r →
      ∃ K, 0 < K ∧ ∀ z s d, Inside Y z → 0 ≤ s →
        y-d ≤ z → z ≤ y+d → r-d ≤ s → s ≤ r+d →
        -(K*d) ≤ f z s-f y r ∧ f z s-f y r ≤ K*d) : Cont Y f := by
  intro y r i j e ep
  obtain ⟨K,k,h⟩ := b y r i j
  obtain ⟨d,dp,w,_⟩ := smaller (mul_pos ep (inv_pos_iff.mpr k)) ep
  have x := (lt_mul_inv_iff_mul_lt _ _ k).mp w
  refine ⟨d,dp,?_⟩
  intro z s iz js l u t v
  have := h z s d iz js (le_of_lt l) (le_of_lt u) (le_of_lt t) (le_of_lt v)
  grind

theorem weighted {x y r s K d : R} (p : 0 ≤ r) (l : r-d ≤ s) (u : s ≤ r+d)
    (yn : 0 ≤ y) (yb : y ≤ K)
    (b : -(K*d) ≤ y-x ∧ y-x ≤ K*d) :
    -((1+r)*K*d) ≤ s*y-r*x ∧ s*y-r*x ≤ (1+r)*K*d := by
  have nn : 0 ≤ d := by grind
  have := mul_le_mul_of_nonneg_left b.1 p
  have := mul_le_mul_of_nonneg_left b.2 p
  have := mul_le_mul_of_nonneg_right l yn
  have := mul_le_mul_of_nonneg_right u yn
  have := mul_le_mul_of_nonneg_right yb nn
  grind

namespace Arc
variable (a : Arc R E Y m) {y z s : R}

theorem dCont : Cont Y (fun y _ => -a.d1 y) := by
  apply continuous
  intro y r i j
  refine ⟨m*m,mul_pos a.pos a.pos,?_⟩
  intro z s d k l f g _ _
  have t := a.shift _ _ _ _ _ _ _ i k a.unit a.unit f g
  change -(m*m*d) ≤ -(a.B a.one ((a.A z).G a.one))-(-(a.B a.one ((a.A y).G a.one))) ∧
     -(a.B a.one ((a.A z).G a.one))-(-(a.B a.one ((a.A y).G a.one))) ≤ m*m*d
  grind

theorem regular : Cont Y a.sec := by
  apply continuous
  intro y r i j
  have p := a.pos
  have t := mul_pos (mul_pos p p) p
  have t' := mul_pos (show 0 < 1+r by grind) (mul_pos t p)
  refine ⟨(1+r)*m*m*m*m+2*m*m*m,by grind,?_⟩
  intro z s d k l ly uy lr ur
  let f := a.f z s
  have bf := a.small z s k l
  have bv := a.image _ _ _ i (a.image _ _ _ i (a.small _ _ i j))
  have δ := a.shift _ _ _ _ _ _ _ i k bf bv ly uy
  have w := a.bound _ _ _ _ _ k bf bv
  have h := weighted j lr ur w.1 w.2 δ
  have q := a.shift _ _ _ _ _ _ _ i k bf (a.image _ _ _ i a.unit) ly uy
  have x := a.shift _ _ _ _ _ _ _ i k (a.image _ _ _ k bf) a.unit ly uy
  have u := a.diff i k j l
  have v := a.relocate y z s
  simp only [Z,G] at u v
  grind

def series : Series R := ⟨fun _ => m, fun y => -a.d1 y,a.sec⟩

theorem good : a.series.Good Y := ⟨Cont.const _,a.dCont,a.regular⟩

theorem value (i : Inside Y y) (j : 0 ≤ r) : a.series.atR y r = a.rho y r := by
  have hm : (a.A y).B (a.A y).one (a.A y).one = m := by rw [a.change,a.fixed,a.mass]
  have h := Form.expansion (a.A y) (p:=a.d1 y/m) (a.solve y r i j) hm (by
    rw [a.change,a.fixed,Field.div_eq_mul_inv]
    have := congrArg (· * a.d1 y) (Field.mul_inv_cancel (show m ≠ 0 by have := a.pos; grind))
    change a.d1 y = _
    grind)
  rw [a.change,a.fixed,Field.div_eq_mul_inv] at h
  have := congrArg (· * a.d1 y) (Field.mul_inv_cancel (show m ≠ 0 by have := a.pos; grind))
  change m+r*(-a.d1 y+r*a.B (a.f y r) ((a.A y).G ((a.A y).G a.one))) = a.B _ _
  rw [h,show -m*(a.d1 y*m⁻¹) = -a.d1 y by grind]

theorem second (i : Inside Y y) : a.series.sec y 0 = a.d2 y := by
  have h := Form.second _ (a.solve y 0 i (le_refl _))
  rw [a.change,a.fixed] at h
  exact h

theorem test (i : Inside Y y) (j : 0 ≤ r)
    (fp : a.d1 y = m*p) (hp : 0 ≤ p) : Stieltjes m p r (a.series.atR y r) := by
  have hm : (a.A y).B (a.A y).one (a.A y).one = m := by rw [a.change,a.fixed,a.mass]
  have s := a.solve y r i j
  have v := Form.lower (a.A y) j s hm (p:=p) (by rw [a.change,a.fixed]; exact fp) hp
  have w := Form.bound (a.A y) j s hm
  rw [a.change,a.fixed] at v w
  rw [a.value i j]
  exact tests j a.pos hp v w
#print axioms regular
#print axioms test
end Arc
end Cr

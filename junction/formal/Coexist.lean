import CoexistTree
import CoexistExample
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {z : Params R}

/-- Right derivative at rate zero, expressed directly with secants. -/
def RightSlope (f : R → R) (d : R) :=
  ∀ e, 0 < e → ∃ t, 0 < t ∧ ∀ r, 0 < r → r < t →
    d-e < (f r-f 0)/r ∧ (f r-f 0)/r < d+e

theorem derivative {a : Series R} {y Y : R} (h : a.Good Y) (i : Inside Y y) :
    RightSlope (a.atR y) (a.d y) := by
  intro e ep
  obtain ⟨t,tp,w⟩ := h.gap y 0 i (le_refl _) e ep
  refine ⟨t,tp,?_⟩
  intro r rp rt
  have v := w y r i (le_of_lt rp) (by grind) (by grind) (by grind) (by grind)
  rw [Series.gap_zero] at v
  have l : (a.atR y r-a.atR y 0)/r = a.gap y r := by
    rw [Series.at_zero,Series.atR,Field.div_eq_mul_inv]
    have u := Field.mul_inv_cancel (show r ≠ 0 by grind)
    have := congrArg (· * a.gap y r) u
    grind
  rw [l]
  exact v

def Coexistence (Y : R) (M : R → R → R) :=
  ∃ y, 0 < y ∧ y < Y ∧ (∃ d, 0 < d ∧ RightSlope (M y) d) ∧
    (∀ r, 0 ≤ r → M y 0 ≤ M y r) ∧ ∃ r, 0 < r ∧ M y r = M y 0

theorem coexist (hc : CompleteUnit R) (e : Cert z) (d : Model z) :
    Coexistence z.Y d.total.atR := by
  have iz : Inside z.Y 0 := ⟨le_refl _,le_of_lt e.ypos⟩
  have iy : Inside z.Y z.Y := ⟨le_of_lt e.ypos,le_refl _⟩
  have g : d.q 0 ≤ z.n*z.t+1/z.n := by
    have := ((d.long 0 iz).firstBounds e iz).2
    grind
  have start : 0 < d.total.d 0 := by
    rw [(d.jet iz).2.1]
    exact startSlope e g
  have endp : d.total.d z.Y < 0 := by
    rw [(d.jet iy).2.1]
    exact endSlope e ((d.long _ iy).firstBounds e iy).1
  have strict (r : R) (p : 0 < r) : d.total.v 0 < d.total.atR 0 r := by
    rw [(d.jet iz).1]
    exact (d.transfer e iz (le_of_lt p)).start e p (d.qnonnegative e iz) g (d.sv _ iz _ (le_of_lt p))
  have curv (y : R) (i : Inside z.Y y) (a : d.total.d y = 0) : d.total.sec y 0 < 0 := by
    rw [(d.jet i).2.1] at a
    rw [(d.jet i).2.2]
    exact down e (shortSecond e d.short) ((d.long y i).variance e i) a
  have ip : 0 < 24*initial z := by
    have := e.m
    have := halfPos (R:=R)
    have := mul_pos halfPos e.npos
    unfold initial
    grind
  obtain ⟨y,p,q,h,m,r,l,k⟩ := Series.transition hc e.ypos ip d.regular start strict endp curv
    (fun _ i _ hr => d.high e i hr)
  exact ⟨y,p,q,⟨_,h,derivative d.regular ⟨le_of_lt p,le_of_lt q⟩⟩,m,r,l,k⟩

theorem threshold_witness (hc : CompleteUnit R) :
    let z := Sample.data R
    Cert z ∧ (2:R)/9 < z.K*z.L^2 ∧ z.K*z.L^2 < (2:R)/9 + 1/1000000000000 ∧
      ∀ d : Model z, Coexistence z.Y d.total.atR := by
  let z := Sample.data R
  have h : Cert z := Sample.exampleCert
  have u : z.K*z.L^2 = z.K*z.L*z.L := by grind
  exact ⟨h,u.symm ▸ h.near,u.symm ▸ h.close,coexist hc h⟩

#print axioms coexist
#print axioms threshold_witness
end Coexist

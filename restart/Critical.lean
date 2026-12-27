import CriticalForm
import CriticalCount
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}

variable {d n : Nat}

theorem witness (hc : CompleteUnit R)
    (ef : Expr f) (eu : Expr u) (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, 0 ≤ x → 0 < u x)
    (nc : ∃ x, 0 < x ∧ f x/u x ≠ f 0/u 0) :
    ∃ x, 0 ≤ x ∧ W f g u v x ≠ 0 := by
  let c := f 0/u 0
  obtain ⟨x,hx,ne⟩ := nc
  have hy : 0 < u x := pos x (by grind)
  have ha : c*u 0 = f 0 := denom (pos 0 (by grind))
  apply Classical.byContradiction
  intro no
  have wz : ∀ t, 0 < t → t < x →
      W (fun y => f y-c*u y) (fun y => g y-(0*u y+c*v y)) u v t = 0 := by
    intro t p _
    have h : W f g u v t = 0 := by
      by_cases e : W f g u v t = 0
      · exact e
      exact False.elim (no ⟨t,by grind,e⟩)
    unfold W at *
    grind
  have e := propagate hc hx (ef.sub ((Expr.const c).mul eu)) eu
    (df.sub ((Diff.const c).mul du)) du (fun t l _ => pos t l) (.inl (by grind)) wz
  have k := e.2
  have r : f x/u x*u x = f x := denom hy
  have y : f x/u x-c = 0 := Minimal.cancel (a:=u x) (by grind) (by grind)
  exact ne (show f x/u x=c by grind)

/-- Inductive count for the numerator of the rational derivative.
    Zeros allows arbitrary finite selections with multiplicities. -/
theorem count (hc : CompleteUnit R)
    (hf : Form false (d+1) f) (hu : Form true (d+1) u)
    (df : Diff f g) (du : Diff u v)
    (nz : ∃ x, 0 ≤ x ∧ W f g u v x ≠ 0)
    (sel : Zeros (W f g u v) (Nonneg R) n) : n < d := by
  induction d generalizing f g u v n with
  | zero =>
    have gf := (hf.deriv df).zeroDegree
    have vu := (hu.deriv du).zeroDegree
    obtain ⟨x,_,h⟩ := nz
    apply False.elim
    apply h
    unfold W
    rw [gf,vu]
    grind
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hg := hf.deriv df
      have hv := hu.deriv du
      obtain ⟨p,ep,dp⟩ := hg.expr.diff
      obtain ⟨q,eq,dq⟩ := hv.expr.diff
      have de := (dp.mul du).sub (df.mul dq)
      let w := fun x => (p x*u x+g x*v x) - (g x*v x+f x*q x)
      have link : ∀ x, u x*W g p v q x = W (W f g u v) w v q x := by
        intro x; unfold W w; grind
      have eg : Expr (W g p v q) := (ep.mul hv.expr).sub (hg.expr.mul eq)
      have ew : Expr (W f g u v) := (hg.expr.mul hu.expr).sub (hf.expr.mul hv.expr)
      have px : ∀ x, 0 ≤ x → 0 < u x := fun x l => (hu.sign x l).2 (by omega)
      have pv : ∀ x, 0 ≤ x → 0 < v x := fun x l => (hv.sign x l).2 (by omega)
      obtain ⟨roll,imp⟩ := descend hc ew eg de hv.expr eq dq hu.expr pv px link
      obtain ⟨tail,h⟩ := reduce roll sel
      have j := ih hg hv dp dq (imp nz h) tail
      omega

/-- A nonconstant ratio of degree at most d over a denominator of degree d
    with strictly positive coefficients. Any selection of nonnegative
    derivative zeros counted with multiplicity has cardinality at most d-1.
    W = f' u - f u'. The denominator u² is nonvanishing on this domain.
    No Rolle, analyticity or derivative nondegeneracy premise. -/
theorem criticalPoints (hc : CompleteUnit R)
    (hf : Minimal.Series (d+1) f) (hu : Form true (d+1) u)
    (df : Diff f g) (du : Diff u v)
    (nc : ∃ x, 0 < x ∧ f x/u x ≠ f 0/u 0)
    (sel : Zeros (W f g u v) (Nonneg R) n) : n+1 ≤ d := by
  have h := Form.general hf
  have px : ∀ x, 0 ≤ x → 0 < u x := fun x l => (hu.sign x l).2 (by omega)
  exact count hc h hu df du (witness hc h.expr hu.expr df du px nc) sel

#print axioms criticalPoints
end Critical

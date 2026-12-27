import FixedLaw
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {u : Nat → R} {w : R}

def top (f : R → R) (t : R) := 1+(1-t)*f t
def bot (f : R → R) (t : R) := 1-(2*t-1)*f t
def compact (f : R → R) (t : R) := top f t/bot f t
def chart (r : R) := 1-(2+r)⁻¹
def mean (d : Nat) (δ : R) (u : Nat → R) :=
  FiniteChain.mean (H d δ) (states d) (fun i _ => u i) 0

theorem chartInfo (h : 0 ≤ r) :
    (2+r)*(1-chart r)=1 ∧ 1 ≤ 2*chart r ∧ chart r < 1 := by
  have p : 0 < 2+r := by grind
  have inv := Field.mul_inv_cancel (show 2+r ≠ 0 by grind)
  have := inv_pos_iff.mpr p
  have := mul_nonneg h (le_of_lt (inv_pos_iff.mpr p))
  unfold chart; grind

theorem positive (b : Bound n w f) (s : 4*((n:R)+1)*w < 1) (l : 0 ≤ t) (h : t ≤ 1) :
    0 < top f t ∧ 0 < bot f t := by
  have a := atUnit b (x:=t) (by grind) h
  have := Universal.interval (show -1 ≤ 1-t by grind) (show 1-t ≤ 1 by grind) a.1 a.2
  have := Universal.interval (show -1 ≤ 2*t-1 by grind) (show 2*t-1 ≤ 1 by grind) a.1 a.2
  unfold top bot
  grind

theorem responseMean (h : Safe d δ) (m : Near d u A) (v : Response d δ u f)
    (hr : 0 ≤ r) (b : 0 < bot f (chart r)) :
    mean d δ u r = compact f (chart r) := by
  let x := 1-chart r
  let c := (bot f (chart r))⁻¹
  have e : 1-x = chart r := by unfold x; grind
  have t : (2+r)*x=1 := (chartInfo hr).1
  have k : c * bot f (chart r) = 1 := Field.inv_mul_cancel (by grind)
  have g : compact f (chart r) = c*(1+x*f (chart r)) := by
    unfold compact top c x; rw [Field.div_eq_mul_inv]; grind
  have a := physical (t:=0) h u m.pos
  apply Eq.symm
  apply ((a.uniqueMean (nd d) m.norm hr).2 _).mp
  refine ⟨fun i => c*vec d (δ*x) i,?_,?_⟩
  · have z : (fun i => u i*(c*vec d (δ*x) i)) = fun i => c*(u i*vec d (δ*x) i) := by
      funext; grind
    rw [z,scale,v x,e,g]
  · intro i hi
    have z : (fun j => c*vec d (δ*x) j * L (H d δ) i j 0 r) =
        fun j => c*(vec d (δ*x) j * L (H d δ) i j 0 r) := by funext; grind
    rw [z,scale,vecSolve t δ hi,g]
    have k' : c*(1-(2*(1-x)-1)*f (chart r)) = 1 := by rw [e]; exact k
    have := congrArg (· * (c*f (chart r))) t
    grind

theorem polys (h : Expr f) : Expr (top f) ∧ Expr (bot f) :=
  ⟨(Expr.const _).add (((Expr.const _).sub Expr.id).mul h),
    (Expr.const _).sub ((((Expr.const _).mul Expr.id).sub (Expr.const _)).mul h)⟩

theorem wronskian (u : Expr f) {a b : R → R} (l : Diff (top f) a) (h : Diff (bot f) b)
    (t : R) : a t*bot f t-top f t*b t=E 1 f t+f t*f t := by
  obtain ⟨_,_,k⟩ := u.diff
  have da := l.unique ((Diff.const 1).add (((Diff.const 1).sub Diff.id).mul k)) t
  have db := h.unique ((Diff.const 1).sub ((((Diff.const 2).mul Diff.id).sub (Diff.const 1)).mul k)) t
  rw [eqE k]
  unfold top bot
  grind

theorem compactDeriv (u : Expr f) (h : 0 < bot f t) :
    HasDerivative (compact f) t ((E 1 f t+f t*f t)/(bot f t*bot f t)) := by
  obtain ⟨_,_,l⟩ := (polys u).1.diff
  obtain ⟨_,_,k⟩ := (polys u).2.diff
  rw [←wronskian u l k]
  exact Critical.slope l k t h

#print axioms responseMean
#print axioms compactDeriv
end Fixed

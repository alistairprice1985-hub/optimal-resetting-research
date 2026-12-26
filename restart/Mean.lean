import Mixture
import Upper
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}
open Mixture

/-- A tail choice with one weight uses one slow exponential. Every
    longer list adds one rate-two stage to all components. -/
def duration (a : R) : List R → R
| [] => 0
| w::ws => if ws.isEmpty then w*a⁻¹ else (w+ws.sum)*2⁻¹ + duration a ws

theorem jet (a : R) (ha : 0 < a) (ws : List R) :
    ∃ w : Fn R, Bdd w ∧ ∀ h : R,
     series a (1+h) ws = a*ws.sum +
      h*(2*a*duration a ws - 2*ws.sum + h*w 0 h) := by
  induction ws with
  | nil =>
    refine ⟨_, Bdd.const 0,?_⟩
    intro h
    simp only [series,duration,List.sum_nil]
    grind
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨_,Bdd.const 0,?_⟩
      intro h
      have := Field.inv_mul_cancel (show a ≠ 0 by grind)
      simp [duration,series]
      grind
    | cons y ys =>
      obtain ⟨w,b,e⟩ := ih
      have v := (Bdd.const (2*a*duration a (y::ys)-2*(y::ys).sum)).add
        (((Bdd.const 1).add Bdd.rate).mul b)
      refine ⟨_,v,?_⟩
      intro h
      have ho := zero_lt_one (R:=R)
      have := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
      rw [series,duration,List.sum_cons]
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      rw [e]
      grind

theorem Bdd.pow (hp : Bdd p) (k : Nat) : Bdd (fun t r => p t r ^ k) := by
  induction k with
  | zero => simp only [Semiring.pow_zero]; exact Bdd.const _
  | succ k ih => simp only [Semiring.pow_succ]; exact ih.mul hp

theorem meanOne (m : Nat) {a e u : R} (ha : 0 < a)
    {ws : List R} (norm : ws.sum = 1) (law : ∀ z : R,
      (2-z)*series a z ws = 2-(2-a)*z +
        e*(-2*(1-z)^(m+3)+(2-z)*z^m*(u*(1-z)^2))) :
    duration a ws = 1 := by
  obtain ⟨w,b,j⟩ := jet a ha ws
  let d := 2*a*duration a ws - 2
  have v := (Bdd.const (-d)).add (((Bdd.const 1).add Bdd.rate.neg).mul b)
  have s := ((Bdd.const (-2:R)).mul (Bdd.rate.neg.pow (m+1))).add
    ((((Bdd.const 1).add Bdd.rate.neg).mul (((Bdd.const 1).add Bdd.rate).pow m)).mul
       (Bdd.const u))
  have hb := v.add ((s.mul (Bdd.const e)).neg)
  have hz : d - a - (a-2) = 0 := by
    apply fermat (t:=(0:R)) (by grind) zero_le_one (zero_lt_one (R:=R)) hb
    intro h _ _
    have l := law (1+h)
    rw [j,norm,show 1-(1+h) = -h by grind,Semiring.pow_succ _ (m+2),
      Semiring.pow_succ _ (m+1)] at l
    unfold d
    grind
  unfold d at hz
  have iv := Field.inv_mul_cancel (show a ≠ 0 by grind)
  have tz : 2*a*duration a ws = 2*a := by grind
  have := congrArg (fun x => a⁻¹*x) tz
  grind
#print axioms meanOne
end Upper

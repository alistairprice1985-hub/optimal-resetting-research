import CorrectFast
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
open Short.Vol
variable {N S O H : R → R → R} {Q : R → Jet R}
variable {σ : Kernel (1:R)} {τ : Kernel c}
theorem fastScale {a : R} (p : 0 < a) (h : Curve X) (k : Curve Y)
    (i : ∀ r, 0≤r → (Y r).v=a*(X r).v) (m : Fast X) : Fast Y := by
  intro r l
  have q : 0≤r := by grind
  have j := jetEq (k.diff.sub (scaleC a h).diff) q (show r<r+1 by grind)
    (fun t u _ => by simp only [Correct.scale,times,fixed,i t u];grind)
  have := mul_le_mul_of_nonneg_left (m _ l) (le_of_lt p)
  simp only [Correct.scale,times,fixed] at j
  rw [i r q, show (Y r).d=a*(X r).d by grind]
  grind

theorem fastBoth (hc : CompleteUnit R) (p : Path b c σ τ N S O H) (z : Matches b c N S H P X Y U) :
    Fast X ∧ Fast Y := by
  have l := p.length
  have bp := p.first
  have cp := p.last
  have i : Inside 1 b := ⟨bp,by grind⟩
  have j : Inside c c := endpoint (le_of_lt cp)
  have k : Inside (1:R) 1 := endpoint zero_le_one
  constructor
  · refine fastTransfer hc (p.full.sin.entire k) ?_ z.factors.s.toCurve ?_
    · intro r hr
      dsimp only
      rw [←(z.identify r hr).2.1]
      exact p.full.sin.represent hc p.full.cos k r hr
    rw [sinInit]
    have h : (1:R)^5 ≤ 120*coeff σ.op (mono 1) 1 2 := s2 σ 1 k
    rw [Semiring.one_pow] at h
    grind
  let a := coeff σ.op (mono 0) b
  let d := coeff τ.op (mono 1) c
  have t := p.full.cos.entire i
  have q := p.suffix.sin.entire j
  obtain ⟨B,_,v,u⟩ := buildProduct hc t q zero_lt_one
    (p.full.cos.represent hc p.full.cos i) (p.suffix.sin.represent hc p.suffix.cos j)
  apply fastScale zero_lt_one v.curve z.factors.v.toCurve
  · intro r hr
    rw [u r hr,(z.identify r hr).2.2.1];grind
  apply fast hc v
  have y : b^4 ≤ 24*a 2 := c2 σ b i
  have x : c^5 ≤ 120*d 2 := s2 τ c j
  have e : 1 ≤ 8*(b^4+c^4) := by
    have m := sq_nonneg (a:=b-c)
    have n := sq_nonneg (a:=b^2-c^2)
    rw [show b=1-c by grind] at m n ⊢
    have := mul_nonneg m (show 0≤(1-c)^2+c^2+1 by
      have := sq_nonneg (a:=1-c);have := sq_nonneg (a:=c);grind)
    have t : 1 ≤ 2*((1-c)^2+c^2) := by grind
    have := YLow.product zero_le_one zero_le_one t t
    grind
  have v₁ : 0 ≤ a 1*d 1 := mul_nonneg (t.nn 1) (q.nn 1)
  have := mul_le_mul_of_nonneg_right e (le_of_lt cp)
  have := mul_le_mul_of_nonneg_right y (le_of_lt cp)
  have := mul_nonneg (t.nn 2) (le_of_lt cp)
  change 1*con a d 0 ≤ 2000*(1*con a d 2)
  have e₀ : a 0=1 := cosInit _ _
  have e₁ : d 0=c := sinInit _ _
  simp only [con,shift,e₀,e₁]
  grind
#print axioms fastBoth
end Correct

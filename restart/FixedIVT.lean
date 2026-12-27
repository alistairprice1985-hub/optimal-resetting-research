import FixedLevel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}

theorem crossUnit (hc : CompleteUnit R) (ef : Expr f) (l : f 0 < 0) (u : 0 < f 1) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ f x=0 := by
  let S := fun x => 0 ≤ x ∧ x ≤ 1 ∧ f x < 0
  have z : S 0 := ⟨le_refl _,zero_le_one,l⟩
  obtain ⟨s,hi,lo⟩ := hc S z (fun _ a => ⟨a.1,a.2.1⟩)
  have a := hi _ z
  have b := lo 1 (fun _ h => h.2.1)
  refine ⟨s,a,b,?_⟩
  obtain ⟨v,bv,e⟩ := ef.regular s
  by_cases i : f s < 0
  · have sl : s < 1 := by grind
    obtain ⟨d,p,h⟩ := keepsign (show 0 < -f s by grind) (le_refl _) zero_le_one bv.neg
    obtain ⟨x,xp,xd,xl⟩ := smaller p (show 0 < 1-s by grind)
    have j := h x (by grind) xd
    have := e x
    have := hi (s+x) ⟨by grind,by grind,by grind⟩
    grind
  by_cases i' : 0 < f s
  · obtain ⟨d,p,h⟩ := keepsign i' (le_refl _) zero_le_one bv
    obtain ⟨x,xp,xd,_⟩ := smaller p p
    have := lo (s-x) (by
      intro y k
      have le := hi y k
      by_cases lt : s-x < y
      · have j := h (y-s) (by grind) (by grind)
        have e1 := e (y-s)
        rw [show s+(y-s)=y by grind] at e1
        have := k.2.2
        grind
      grind)
    grind
  grind

theorem move (hc : CompleteUnit R) (ef : Expr f) (a b : R) (ab : a < b)
    (l : f a < 0) (u : 0 < f b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x=0 := by
  have h : Expr (fun x => a+x*(b-a)) := (Expr.const _).add (Expr.id.mul (Expr.const _))
  obtain ⟨x,p,q,j⟩ := crossUnit hc (ef.comp h)
    (by rw [show a+0*(b-a)=a by grind]; exact l)
    (by rw [show a+1*(b-a)=b by grind]; exact u)
  have := mul_nonneg p (show 0 ≤ b-a by grind)
  have := mul_le_mul_of_nonneg_right q (show 0 ≤ b-a by grind)
  exact ⟨_,by grind,by grind,j⟩

theorem anchor (hc : CompleteUnit R) (h : Bound d B p) (s : 8*((d:R)+1)*B < 1) :
    ∃ a c : R, -1 ≤ a ∧ a ≤ 1 ∧ 1 ≤ 2*(1+2*c) ∧ (1+2*c)*a=c ∧ p a = -c ∧
      -((d:R)+1)*B ≤ c ∧ c ≤ ((d:R)+1)*B := by
  let a := (4:R)⁻¹
  have u : 4*a=1 := Field.mul_inv_cancel (by grind)
  let f := fun x => x+(1-2*x)*p x
  have e : Expr f := Expr.id.add (((Expr.const _).sub ((Expr.const _).mul Expr.id)).mul (asExpr h))
  have b1 := atUnit h (x:=-a) (by grind) (by grind)
  have b2 := atUnit h (x:=a) (by grind) (by grind)
  obtain ⟨x,l,r,j⟩ := move hc e (-a) a (by grind)
    (by unfold f; have := congrArg (·*p (-a)) u; grind)
    (by unfold f; have := congrArg (·*p a) u; grind)
  have := atUnit h (x:=x) (by grind) (by grind)
  unfold f at j
  exact ⟨x,-p x,by grind,by grind,by grind,by grind,by grind,by grind,by grind⟩
end Fixed

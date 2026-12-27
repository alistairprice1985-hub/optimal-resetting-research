import BandUnit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
open Short.Vol
variable {a b x y : R} {f F : R → R}
theorem affine (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1)
    (i : 0 ≤ x) (j : x ≤ y) (k : y ≤ 1) :
    0 ≤ a+b*x ∧ a+b*x ≤ a+b*y ∧ a+b*y ≤ 1 := by
  have := mul_nonneg hb i
  have := mul_le_mul_of_nonneg_left j hb
  have := mul_le_mul_of_nonneg_left k hb
  grind

theorem pull (p : Control 1 f F) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    Control 1 (fun x => f (a+b*(clip x).val)) (fun x => F (a+b*x)) := by
  intro x y i j k
  obtain ⟨u,v,w⟩ := affine ha hb h i j k
  dsimp only
  rw [clipEq ⟨i,le_trans j k⟩,clipEq ⟨le_trans i j,k⟩]
  exact p _ _ u v w

theorem patchConst (hc : CompleteUnit R) {g : R → R}
    (inc : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → F x ≤ F y)
    (step : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
       -((y-x)*(F y-F x)) ≤ g y-g x ∧ g y-g x ≤ (y-x)*(F y-F x)) :
    g 1=g 0 := by
  have a := patchVariation (g:=g) hc zero_le_one inc (by
    intro x y i j k; have := step x y i j k; grind)
  have b := patchVariation (g:=fun x => -g x) hc zero_le_one inc (by
    intro x y i j k; have := step x y i j k; grind)
  grind

theorem change (hc : CompleteUnit R) (p : BV 1 f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    b*(unitLaw hc).I (fun t => f (a+b*t.val))=I f (a+b)-I f a := by
  obtain ⟨F,u⟩ := p
  have q := pull u ha hb h
  let g := fun x => f (a+b*(clip x).val)
  have i : I g 0=0 := (q.integral hc ⟨le_refl _,zero_le_one⟩).zero
  have z := patchConst (g:=fun t => I f (a+b*t)-b*I g t) (F:=fun t => 2*b*F (a+b*t)) hc
    (by
      intro x y m n k
      obtain ⟨r,s,t⟩ := affine ha hb h m n k
      exact mul_le_mul_of_nonneg_left (u.inc r s t) (by grind))
    (by
      intro x y m n k
      obtain ⟨r,s,t⟩ := affine ha hb h m n k
      have j := u.local hc r s t
      have d := q.local hc m n k
      change -( (y-x)*(F (a+b*y)-F (a+b*x))) ≤ I g y-I g x-(y-x)*f (a+b*(clip x).val)
        ∧ I g y-I g x-(y-x)*f (a+b*(clip x).val) ≤ (y-x)*(F (a+b*y)-F (a+b*x)) at d
      rw [clipEq ⟨m,le_trans n k⟩] at d
      have := mul_le_mul_of_nonneg_left d.1 hb
      have := mul_le_mul_of_nonneg_left d.2 hb
      grind)
  simp only [Semiring.mul_one,show a+b*0=a by grind,i] at z
  change b*I g 1=_
  grind

#print axioms change
end Band

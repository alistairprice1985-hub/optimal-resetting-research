import RippleSpacing

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {w₀ : R}
namespace Spacing
variable (p : Spacing M u)
include p

private theorem debit (hx : 0<x) (hd : 0<d) (hc : 0<c) (l : c≤8*d)
    (e : w₀*d*c=x*(u^2-1)) :
    0≤w₀ ∧ x≤8*M*w₀*d^2 := by
  have s := p.square
  have h := p.big
  have z : 0<w₀ := by
    apply (mul_lt_mul_iff_of_pos_right (mul_pos hd hc)).mp
    have := mul_pos hx (show 0<u^2-1 by grind)
    grind
  have q := mul_le_mul_of_nonneg_left l (le_of_lt (mul_pos (mul_pos p.mp z) hd))
  have i := congrArg (fun t => M*t) e
  have j := congrArg (fun t => x*t) s.2.2
  have := mul_pos hx p.up
  exact ⟨le_of_lt z,by grind⟩

theorem lowDrop (hx : 0<x) (hy : 0<y) (r : x=u^2*y) :
    0≤lowPay M u x-lowPay M u y ∧
    (u*x≤1 → x≤8*M*(lowPay M u x-lowPay M u y)*(x-1)^2) := by
  by_cases h : u*x≤1
  · have t := p.lowCut h hx
    have j := mul_lt_mul_of_pos_right p.square.1 hy
    have h' := mul_le_mul_of_nonneg_left (show y≤x by grind) (le_of_lt p.up)
    have u₀ := p.up
    have v := p.square.1
    have i := p.top
    have b := mul_le_mul_of_nonneg_right i (show 0≤1-x by grind)
    have f := mul_nonneg (show 0≤2-u by grind) (show 0≤u-1 by have := p.big;grind)
    have l : u^2-x≤8*(1-x) := by grind
    have a : x*(1-x)⁻¹*(1-x)=x := by rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)];grind
    have c : y*(1-y)⁻¹*(u^2-x)=x := by
      rw [show u^2-x=(1-y)*u^2 by grind,←Semiring.mul_assoc,Semiring.mul_assoc y,
        Field.inv_mul_cancel (by grind)];grind
    have e : (x*(1-x)⁻¹-y*(1-y)⁻¹)*(1-x)*(u^2-x)=x*(u^2-1) := by
      have := congrArg (fun z => z*(u^2-x)) a
      have := congrArg (fun z => z*(1-x)) c
      grind
    have d := p.debit hx (show 0<1-x by grind) (show 0<u^2-x by grind) l e
    rw [lowPay,if_pos h,lowPay,if_pos (show u*y≤1 by grind)]
    exact ⟨d.1,fun _ => by rw [show (x-1)^2=(1-x)^2 by grind];exact d.2⟩
  rw [lowPay,if_neg h]
  have := p.lowRange hy;grind

theorem highDrop (hx : 0<x) :
    0≤highPay M u x-highPay M u (u^2*x) ∧
    (u≤x → x≤8*M*(highPay M u x-highPay M u (u^2*x))*(x-1)^2) := by
  by_cases h : u≤x
  · have i := p.big
    have z := p.square
    have j := mul_lt_mul_of_pos_right z.1 hx
    have b := mul_le_mul_of_nonneg_right z.2.1 (show 0≤x-1 by grind)
    have f := mul_nonneg (show 0≤2-u by have := p.top;grind) (show 0≤u-1 by grind)
    have l : u^2*x-1≤8*(x-1) := by grind
    have a := Field.inv_mul_cancel (a:=x-1) (by grind)
    have c := Field.inv_mul_cancel (a:=u^2*x-1) (by grind)
    have e : ((x-1)⁻¹-(u^2*x-1)⁻¹)*(x-1)*(u^2*x-1)=x*(u^2-1) := by
      have := congrArg (fun z => z*(u^2*x-1)) a
      have := congrArg (fun z => z*(x-1)) c
      grind
    have d := p.debit hx (show 0<x-1 by grind) (show 0<u^2*x-1 by grind) l e
    rw [highPay,if_pos h,highPay,if_pos (show u≤u^2*x by grind)]
    exact ⟨d.1,fun _ => d.2⟩
  rw [highPay,if_neg h]
  have := p.highRange (u^2*x);grind

theorem drop (hx : 0<x) (hy : 0<y) (r : x=u^2*y) :
    0≤pay M u x-pay M u y ∧
    (u*x≤1 ∨ u≤x → x≤8*M*(pay M u x-pay M u y)*(x-1)^2) := by
  obtain ⟨a,b⟩ := p.lowDrop hx hy r
  obtain ⟨c,d⟩ := p.highDrop hx
  unfold pay;rw [←r]
  have w := mul_nonneg (le_of_lt p.mp) (sq_nonneg (a:=x-1))
  have := mul_nonneg w a
  have := mul_nonneg w c
  refine ⟨by grind,?_⟩
  rintro (i|i)
  · have := b i;grind
  have := d i;grind

theorem quiet (hx : 0<x) (hy : 0<y) (r : x=u^2*y) (e₀ : Exponential E)
    (budget : (2:R)^n=1024*M) (wt : t≤1) (quiet : t=0 ∨ u*x≤1 ∨ u≤x) :
    8192*M*(t*pulse E n x)≤pay M u x-pay M u y := by
  have d := p.drop hx hy r
  rcases quiet with l|j
  · rw [l];grind
  have a := d.2 j
  have b := kernelBound e₀ (le_of_lt hx) n
  rw [budget] at b
  have c : 0<(x-1)^2 := by
    have := p.big
    by_cases h : x=1
    · rw [h] at j;grind
    have := sq_nonneg (a:=x-1)
    by_cases f : x<1
    · have := mul_pos (show 0<1-x by grind) (show 0<1-x by grind);grind
    have := mul_pos (show 0<x-1 by grind) (show 0<x-1 by grind);grind
  have v := mul_le_mul_of_nonneg_right wt (positive e₀ n (le_of_lt hx))
  have := mul_le_mul_of_nonneg_right v (mul_nonneg (sq_nonneg (a:=M)) (le_of_lt c))
  apply (mul_le_mul_iff_of_pos_right (mul_pos p.mp c)).mp
  grind

end Spacing
end Ripple


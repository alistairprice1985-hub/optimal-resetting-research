import ReflectBase
import ShortSlope
import MomentsTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


theorem sq (q : 0<x) : 0<x^2 := by have := mul_pos q q;grind
theorem lessSq (q : 0≤x) (l : x<y) : x^2<y^2 := by
  have := mul_pos (by grind : 0<y-x) (by grind : 0<y+x);grind
theorem leSq (q : 0≤x) (l : x≤y) : x^2≤y^2 := by
  by_cases h : x=y
  · rw [h];exact le_refl _
  exact le_of_lt (lessSq q (by grind))
theorem natGe {k j : Nat} (p : j≤k) : (j:R)≤(k:R) := by
  induction p with
  | refl => exact le_refl _
  | step _ ih => rw [Semiring.natCast_succ];grind

theorem powEven (x : R) (k : Nat) : (-x)^(2*k)=x^(2*k) := by
  rw [←pow_mul_exp,←pow_mul_exp x,show (-x)^2=x^2 by grind]

theorem evenPos (x : R) (k : Nat) : 0≤x^(2*k) := by
  rw [show 2*k=k+k by omega,Semiring.pow_add]
  have := sq_nonneg (a:=x^k);grind

theorem divSolve (p : 0<x) (y:R) : x*(y/x)=y := by
  rw [Field.div_eq_mul_inv,show x*(y*x⁻¹)=y*(x*x⁻¹) by grind,
    Field.mul_inv_cancel (by grind),Semiring.mul_one]

theorem dpow (d₀ : D f g) (n : Nat) :
    D (fun x => f x^(n+1)) (fun x => ((n+1:Nat):R)*f x^n*g x) := by
  induction n with
  | zero =>
    simp only [Semiring.natCast_succ,Semiring.natCast_zero,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
    exact d₀.eq (by intros;grind)
  | succ n ih =>
    have i := ih.mul d₀
    rw [show (fun x => f x^(n+1+1))=(fun x => f x^(n+1)*f x) by funext x; rw [Semiring.pow_succ]]
    apply i.eq
    intro x _
    rw [Semiring.natCast_succ (n+1),Semiring.pow_succ];grind

def Smooth (f g : R → R) :=
  ∀ a b:R, D (fun x => f (a+b*x)) (fun x => b*g (a+b*x))

theorem affine (a b : R) : D (fun x => a+b*x) (fun _ => b) :=
  ((D.const a).add ((D.const b).mul D.id)).eq (by intros;grind)

theorem Smooth.basic (p : Smooth f g) : D f g := by
  have t := p 0 1
  rw [show (fun x:R => f (0+1*x))=f by funext x;rw [show 0+1*x=x by grind]] at t
  exact t.eq (by intro x _;rw [show 0+1*x=x by grind,Semiring.one_mul])

theorem locateDown (hc : CompleteUnit R) (p : D f g) (l : 0≤a) (h : a<b)
    (v : f b≤f a) : ∃ t, a<t ∧ t<b ∧ g t≤0 := by
  apply Classical.byContradiction
  intro e₀
  have := p.strict hc l h (by
    intro t j i
    have u : ¬g t≤0 := fun hb => e₀ ⟨t,j,i,hb⟩
    grind)
  grind

theorem locateUp (hc : CompleteUnit R) (p : D f g) (l : 0≤a) (h : a<b)
    (v : f a≤f b) : ∃ t, a<t ∧ t<b ∧ 0≤g t := by
  obtain ⟨x,i,j,u⟩ := locateDown hc ((D.const 0).sub p) l h (by grind)
  exact ⟨x,i,j,by grind⟩

theorem weak (hc : CompleteUnit R) (p : D f g) (l : 0≤a) (h : a≤b)
    (v : ∀ x, a<x → x<b → 0≤g x) : f a≤f b := by
  by_cases j : a=b
  · rw [j];exact le_refl _
  by_cases r₀ : f b<f a
  · have t := ((D.const (b-a)).mul (p.sub (D.const (f a)))).sub
      ((D.const (f b-f a)).mul (D.id.sub (D.const a)))
    obtain ⟨x,i,z,q₀⟩ := t.rolle hc l (show a<b by grind) (by grind)
    have := mul_nonneg (show 0≤b-a by grind) (v x i z)
    grind
  grind
end Reflect

import ContrastMoving
import ContrastBuild
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

variable {I J Z₀:Nat → R}
theorem trendExp (e:Switch.BM.Exponential E) (l:Lim F x) :
    Lim (fun i=>E (F i)) (E x) := by
  have t : Lim (fun i=>F i-x) 0 := (l.sub (Lim.const x)).congr (by intro;rfl) (by grind)
  have b : Lim (fun i=>1-(F i-x)) 1 := ((Lim.const 1).sub t).congr (by intro;rfl) (by grind)
  have g : Lim (fun i=>1+(F i-x)) 1 := ((Lim.const 1).add t).congr (by intro;rfl) (by grind)
  have j : Lim (fun i=>(1-(F i-x))⁻¹) 1 := (limInv b zero_lt_one).congr
    (by intro;rfl) (by have := Field.inv_mul_cancel (a:=(1:R)) (by grind);grind)
  have f : Lim (fun i=>E (F i-x)) 1 := by
    apply squeezeLim g j
    apply (b.low zero_lt_one).imp
    intro i p
    refine ⟨e.lower _,?_⟩
    apply (mul_le_mul_iff_of_pos_right p).mp
    rw [Field.inv_mul_cancel (by grind)]
    have := mul_le_mul_of_nonneg_left (e.lower (-(F i-x))) (le_of_lt (e.pos (F i-x)))
    rw [←e.add,show F i-x+ -(F i-x)=0 by grind,e.zero] at this
    grind
  exact (f.mul (Lim.const (E x))).congr (by intro i;rw [←e.add];congr 1;grind) (by grind)

theorem trendCos (e:Switch.BM.Exponential E) (l:Lim F x) (s:Lim G z) :
    Lim (fun i=>cos E (F i) (G i)) (cos E x z) :=
  (Lim.const (2:R)⁻¹).mul ((trendExp e (s.mul l)).add (trendExp e (limNeg (s.mul l))))

theorem trendSin (e:Switch.BM.Exponential E) (l:Lim F x) (s:Lim G z) (p:0<z) :
    Lim (fun i=>sin E (F i) (G i)) (sin E x z) :=
  ((Lim.const (2:R)⁻¹).mul ((trendExp e (s.mul l)).sub (trendExp e (limNeg (s.mul l))))).mul
    (limInv s p)

theorem trendMain (e:Switch.BM.Exponential E) (i:Lim I b) (j:Lim J c)
    (l:Lim F x) (h:Lim G y) (s:Lim Z₀ z) (p:0<z) :
    Lim (fun a=>main E (I a) (J a) (F a) (G a) (Z₀ a)) (main E b c x y z) := by
  have d := ((trendCos e (Lim.const 1) s).sub (Lim.const 1)).mul
    (limInv s.sq (by rw [Semiring.pow_two];exact mul_pos p p))
  have a := trendCos e l s; have w := trendCos e h s
  have u := trendSin e l s p; have v := trendSin e h s p
  have f := trendSin e j s p
  exact ((((d.mul a).mul w).add (((trendSin e (Lim.const 1) s p).mul u).mul w)).add
    ((((trendCos e i s).mul f).mul v).mul a)).add
    ((((trendSin e i s p).mul f).mul (s.sq.mul u)).mul v)
end Contrast

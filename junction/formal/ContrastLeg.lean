import ContrastCoeff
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
variable {κ:Kernel L} {C₀ S₀:R → R → R} {P₀:R → Jet R}
def sin (E:R → R) (x z:R) := Clear.S E z x*z⁻¹
def base (E:R → R) (x z:R) := (Clear.C E z x-1)*(z^2)⁻¹
def cos (E:R → R) (x z:R) := Clear.C E z x

theorem elevate (l:1≤K) (h:0≤x) (u:y≤K^i*x) : y≤K^(i+1)*x := by
  have := mul_le_mul_of_nonneg_right l (mul_nonneg (High.pow_nn (le_trans zero_le_one l) i) h)
  rw [Semiring.pow_succ];grind

theorem legs (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (p:Pair κ C₀ S₀)
    (l:1≤K) (u:∀ x,Inside L x → κ.w x≤K) (j:Inside L x) :
    Packet K 1 (fun r=>C₀ r x) (cos E x) ∧ Packet K 1 (fun r=>S₀ r x) (sin E x) := by
  constructor
  · have a := Clear.expansion hc e x
    apply ofCoeff hc l (p.cos.entire j) (p.cos.represent hc p.cos j) a
    intro i
    have v := (iterBound u (baseCos κ) i).bounds j
    exact ⟨v.1,elevate l (a.entire.nn i) v.2⟩
  have a := Radiant.oddExpansion hc e j.1
  apply ofCoeff hc l (p.sin.entire j) (p.sin.represent hc p.cos j) a
  intro i
  have v := (iterBound u (baseSin κ) i).bounds j
  exact ⟨v.1,elevate l (a.entire.nn i) v.2⟩

theorem Packet.congr (p:Packet K n f g) {f₀ g₀:R → R} (a:∀ x,0<x → f x=f₀ x)
    (b:∀ x,0<x → g x=g₀ x) : Packet K n f₀ g₀ := by
  refine ⟨p.kp,?_,?_⟩
  · obtain ⟨X,t,h⟩ := p.abs
    exact ⟨X,t,fun x l=>(h x l).trans (a x l)⟩
  intro z l
  rw [←a _ (power_pos l 2),←b _ l,←b _ (mul_pos (lt_of_lt_of_le zero_lt_one p.kp) l)]
  exact p.bound _ l

theorem offset (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (p:Pair κ C₀ S₀)
    (l:1≤K) (u:∀ x,Inside L x → κ.w x≤K) (j:Inside L x)
    (a:∀ r,0≤r → C₀ r x=1+r*f r) : Packet K 1 f (base E x) := by
  have v := (Radiant.pairExp hc p j).1
  obtain ⟨g,h,w⟩ := v.shifted hc
  have t : Packet K 1 g (base E x) := by
    apply ofCoeff hc l v.entire.offset h (shiftExpansion hc e x)
    intro i
    exact (iterBound u (baseCos κ) (i+1)).bounds j
  apply t.congr _ (by intros;rfl)
  intro r hr
  obtain ⟨z,hz,q⟩ := DiskProof.positiveRoot hc hr
  have k := w z hz
  rw [cosInit,q,a _ (le_of_lt hr)] at k
  exact le_antisymm ((mul_le_mul_iff_of_pos_left hr).mp (by grind))
    ((mul_le_mul_iff_of_pos_left hr).mp (by grind))

theorem caps (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (p:Pair κ C₀ S₀)
    (l:1≤K) (u:∀ x,Inside L x → κ.w x≤K) (j:0≤L) :
    Packet K 1 (fun r=>flow κ (C₀ r)) (sin E L) ∧
    Packet K 1 (fun r=>1+r*flow κ (S₀ r)) (cos E L) := by
  constructor
  · apply ofCoeff hc l (entireFlow j p.cos) (representFlow hc j p.cos p.cos)
      (Radiant.oddExpansion hc e j)
    intro i
    rw [Semiring.pow_succ K i]
    exact ((iterBound u (baseCos κ) i).times u).primitive.bounds (endpoint j)
  have h : Packet K 1 (fun r=>flow κ (S₀ r)) (base E L) := by
    apply ofCoeff hc l (entireFlow j p.sin) (representFlow hc j p.sin p.cos)
      (shiftExpansion hc e L)
    intro i
    have w := ((iterBound u (baseSin κ) i).times u).primitive.bounds (endpoint j)
    rw [Semiring.pow_succ K i]
    unfold shift Clear.coeffs
    rw [show 2*(i+1)=2*i+1+1 by omega]
    exact w
  apply ((one l).upper.add ((rate l).mul h)).congr (by intros;rfl)
  intro z l
  have := Field.mul_inv_cancel (show z^2≠0 by have := power_pos l 2;grind)
  unfold base cos;grind
end Contrast

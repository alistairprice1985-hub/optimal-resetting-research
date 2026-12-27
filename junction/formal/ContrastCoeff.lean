import ContrastPacket
import ContrastBand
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

theorem sumMono (h:High.Sum U x) (u:High.Sum G y) (l:0≤a) (p:∀ j,U j≤a*G j) : x≤a*y := by
  apply h.2
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left (u.1 n) l)
  induction n with
  | zero => simp only [Moments.partialSum];grind
  | succ n ih => rw [Moments.partialSum,Moments.partialSum];have := p n;grind

theorem powerBound (l:1≤K) (n:Nat) : K^(n+1)≤K*(K^2)^n := by
  have z := le_trans zero_le_one l
  have q := mul_le_mul_of_nonneg_left l z
  have v : K^n≤(K^2)^n := by
    induction n with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero];exact le_refl _
    | succ n ih =>
      rw [Semiring.pow_succ,Semiring.pow_succ]
      exact YLow.product (High.pow_nn z _) z ih (by grind)
  rw [Semiring.pow_succ,CommSemiring.mul_comm _ K]
  exact mul_le_mul_of_nonneg_left v z

theorem ofCoeff (hc:CompleteUnit R) (l:1≤K) (u:Entire F) (r:Represents F f)
    (q:Clear.Expansion G g) (v:∀ i,G i≤F i ∧ F i≤K^(i+1)*G i) : Packet K 1 f g := by
  refine ⟨l,Absolute.repr hc u r,?_⟩
  intro z p
  have j := le_trans zero_le_one l
  have t := q.sum z p
  have d := q.sum (K*z) (mul_pos (lt_of_lt_of_le zero_lt_one l) p)
  refine ⟨?_,?_,?_⟩
  · have := t.1 0;rw [Moments.partialSum] at this;exact this
  · have h := sumMono t (r _ sq_nonneg) zero_le_one (by
      intro i
      rw [Semiring.one_mul]
      exact mul_le_mul_of_nonneg_right (v i).1 (High.pow_nn sq_nonneg _))
    rw [Semiring.one_mul] at h;exact h
  rw [Semiring.pow_succ K 0,Semiring.pow_zero,Semiring.one_mul]
  apply sumMono (r _ sq_nonneg) d j
  intro i
  have h := le_trans (v i).2 (mul_le_mul_of_nonneg_right (powerBound l i) (q.entire.nn i))
  unfold term
  rw [pow_mul_base K z,pow_mul_base (K^2) (z^2)]
  have := mul_le_mul_of_nonneg_right h (High.pow_nn (sq_nonneg (a:=z)) i)
  grind

theorem shiftExpansion (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (x:R) :
    Clear.Expansion (shift (Clear.coeffs x)) (fun z=>(Clear.C E z x-1)*(z^2)⁻¹) := by
  obtain ⟨F,m,v⟩ := (Clear.expansion hc e x).shifted hc
  refine ⟨(Clear.expansion hc e x).entire.offset,?_⟩
  intro z p
  have a := v z p
  rw [Clear.coeffs,show 2*0=0 by omega,Semiring.pow_zero,Tower.fac,Field.inv_one,Semiring.one_mul] at a
  have h := Field.mul_inv_cancel (show z^2≠0 by have := power_pos p 2;grind)
  rw [a,show (1+z^2*F (z^2)-1)*(z^2)⁻¹=F (z^2) by grind]
  exact m _ sq_nonneg
end Contrast

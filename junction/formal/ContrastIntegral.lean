import ArmAbs
import ContrastHigh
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
variable {κ:Kernel L} {C₀ S₀:R → R → R}

def flow (κ:Kernel L) (f:R → R) := κ.I.T (wt κ.w f) L

theorem flowNN (h:0≤L) (u:κ.op.good f) (v:Nonneg L f) : 0≤flow κ f :=
  κ.I.nn (κ.closed u) (fun x p=>mul_nonneg (le_trans zero_le_one (κ.speed _ p)) (v _ p))
    _ (endpoint h)

theorem flowBound (h:0≤L) (u:κ.op.good f) (v:κ.op.good g) (z:Below L f (scale x g)) :
    flow κ f≤x*flow κ g :=
  κ.I.compare (κ.closed u) (κ.closed v) (t:=x) (by
    intro y l
    have := mul_le_mul_of_nonneg_left (z _ l) (le_trans zero_le_one (κ.speed _ l))
    unfold wt scale;unfold scale at *;grind) L (endpoint h)

def integrals (κ:Kernel L) (f:R → R) (n:Nat) := flow κ (iter κ.op f n)

theorem exactFlow (h:0≤L) (s:Solves κ.op f C₀) (p:0≤r) (n:Nat) :
    flow κ (C₀ r)=Moments.partialSum (term (integrals κ f) r) n+r^n*integrals κ (C₀ r) n := by
  induction n with
  | zero => rw [Moments.partialSum,Semiring.pow_zero,integrals,iter];grind
  | succ n ih =>
    have z : integrals κ (C₀ r) n=integrals κ f n+r*integrals κ (C₀ r) (n+1) := by
      exact κ.I.linear (κ.closed (admissible (s.test _ p) n))
        (κ.closed (admissible s.init n)) (κ.closed (admissible (s.test _ p) (n+1)))
        (t:=r) (by intro x l;unfold wt;rw [s.step p n x l];grind) _ (endpoint h)
    rw [ih,z,Moments.partialSum,Semiring.pow_succ];unfold term;grind

theorem flowSign (h:0≤L) (s:Solves κ.op f C₀) (i:Nat) :
    0≤integrals κ f i := flowNN h (admissible s.init i) (Vol.nn s.init s.positive i)

theorem entireFlow (h:0≤L) (s:Solves κ.op f C₀) : Entire (integrals κ f) := by
  refine ⟨flowSign h s,?_⟩
  intro r p
  refine ⟨flow κ (C₀ r),?_⟩
  intro n
  have l : 0≤integrals κ (C₀ r) n :=
    flowNN h (admissible (s.test _ p) n) (Vol.nn (s.test _ p) (s.sign _ p) n)
  have := mul_nonneg (High.pow_nn p n) l
  have := exactFlow h s p n;grind

theorem representFlow (hc:CompleteUnit R) (h:0≤L) (s:Solves κ.op f C₀)
    (v:Solves κ.op (mono 0) S₀) :
    Represents (integrals κ f) (fun r=>flow κ (C₀ r)) := by
  intro r p
  constructor
  · intro n
    have l : 0≤integrals κ (C₀ r) n :=
      flowNN h (admissible (s.test _ p) n) (Vol.nn (s.test _ p) (s.sign _ p) n)
    have := mul_nonneg (High.pow_nn p n) l
    have := exactFlow h s p n;grind
  intro c ub
  obtain ⟨m,pm,b⟩ := s.ub r p
  have t : 0≤2*r := by grind
  have j : Below L (C₀ r) (scale m (S₀ (2*r))) := by
    intro y hy
    have m1 := v.equation (2*r) t y hy
    unfold mono at m1
    rw [Semiring.pow_zero] at m1
    have := mul_nonneg t (κ.op.nn (v.test _ t) (v.sign _ t) _ hy)
    have := mul_le_mul_of_nonneg_left (show 1≤S₀ (2*r) y by grind) pm
    have := b y hy
    unfold scale;grind
  apply (show flow κ (C₀ r)-c≤0 → flow κ (C₀ r)≤c by intro;grind)
  apply Vol.squeeze hc (m:=m*flow κ (S₀ (2*r)))
  intro n
  have a := mul_le_mul_of_nonneg_left (show flow κ (C₀ r)-c≤r^n*integrals κ (C₀ r) n by
    have := exactFlow h s p n;have := ub n;grind) (High.pow_nn (show (0:R)≤2 by grind) n)
  have l : integrals κ (C₀ r) n≤m*integrals κ (S₀ (2*r)) n :=
    flowBound h (admissible (s.test _ p) n) (admissible (v.test _ t) n)
      (estimate (s.test _ p) (v.test _ t) j _)
  have u := mul_le_mul_of_nonneg_left l (High.pow_nn t n)
  have y := Count.sum_nn (n:=n) (x:=term (integrals κ (mono 0)) (2*r))
    (fun i _=>(entireFlow h v).pos t i)
  have w := mul_le_mul_of_nonneg_left
    (show (2*r)^n*integrals κ (S₀ (2*r)) n≤flow κ (S₀ (2*r)) by have := exactFlow h v t n;grind) pm
  rw [pow_mul_base] at u w
  grind
#print axioms representFlow
end Contrast

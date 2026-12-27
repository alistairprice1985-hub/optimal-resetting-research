import WitnessCell
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable {g : Table R}

/-- u₀=1, uᵢ₊₁ is the i-th signed normalized Taylor coefficient
    of a killed resolvent. First compare on the slow segment,
    then along the path from the killing boundary to its peak. -/
structure Resolvent (g : Table R) (N : Nat) (s X : R) : Prop where
  positive : 0<X
  data : ∃ (Ω : Type) (u : Nat → Ω → R) (A B C D : Ω → Prop) (h k : Ω → R)
      (μ : R) (peak sample : Ω) (x : R),
    Barrier A B u h s μ N ∧ Barrier C D u k s 0 N ∧
    (∀ i z, i≤N → (A z ∨ C z) → 0≤u (i+1) z) ∧
    (∀ z, A z → B z → h z=0) ∧ A peak ∧ h peak=1 ∧
    (∀ z, C z → D z → k z=0 ∨ (z=peak ∧ k z=1)) ∧
    C sample ∧ 0<x ∧ X*k sample=x ∧ u (N+1) sample ≤ x*g N s

theorem Resolvent.moment (a : Resolvent g N s X) (hs : 0<s) :
    1 ≤ X*(2*s)^(N+1)*g N s := by
  obtain ⟨Ω,u,A,B,C,D,h,k,μ,p,y,x,b,c,t,w,j,l,d,e,r,q,v⟩ := a.data
  have pp : ∀ i : Nat, 0≤(2*s)^(i+1) := fun _ => High.pow_nn (by grind) _
  have first := b.compare hs (fun i hi z az bz => by
    rw [w z az bz]
    exact mul_nonneg (pp i) (t i z hi (Or.inl az)))
  have second := c.compare hs (fun i hi z cz dz => by
    rcases d z cz dz with j'|⟨rfl,m⟩
    · rw [j']
      exact mul_nonneg (pp i) (t i z hi (Or.inr cz))
    rw [m,←l]
    exact first _ (by omega) _ j)
  have y1 := le_trans (second _ (by omega : N+1≤N+1) y e)
    (mul_le_mul_of_nonneg_left v (pp N))
  have y2 := mul_le_mul_of_nonneg_left y1 (le_of_lt a.positive)
  apply (mul_le_mul_iff_of_pos_left r).mp
  grind

/-- Probe only inspects one weighted moment. The lower moment bound
    suffices to give a quadrature certificate concentrated at time 0,
    using the constant envelopes 1 and 1/X, scaled at each order by
    the exact mass of the exponential moment kernel. -/
theorem probeQuadrature (hs : 0<s) (p : 0<X)
    (b : 1 ≤ X*(2*s)^(N+1)*g N s) : Probe g N s X := by
  let w := fun i : Nat => ((2*s)⁻¹)^(i+1)
  have y : 0<2*s := by grind
  have u := Field.mul_inv_cancel (show 2*s ≠ 0 by grind)
  have z : ∀ i, 2*s*w (i+1)=w i := by
    intro i
    unfold w
    rw [Semiring.pow_succ _ (i+1)]
    grind
  have r : ∀ i, (2*s)^(i+1)*w i=1 := by
    intro i
    unfold w
    rw [←Moments.pow_mul_base,u,Semiring.one_pow]
  have nn : 0 ≤ w N := le_of_lt (Moments.power_pos (inv_pos_iff.mpr y) _)
  refine ⟨p,X,fun i f => w i*f 0,fun _ => 1,fun _ => 1,p,fun _ _ => by grind,
    fun f h l => mul_le_mul_of_nonneg_left (l 0 (le_refl _)) nn,
    fun _ _ => by grind,?_,?_,fun i _ => by simp only [Semiring.mul_one,z]⟩
  · apply (mul_le_mul_iff_of_pos_left (Moments.power_pos y (N+1))).mp
    have := r N
    grind
  · change 2*s*(w 0 * 1) = 1
    rw [Semiring.mul_one]
    change 2*s*((2*s)⁻¹)^1=1
    rw [Semiring.pow_one,u]

theorem Resolvent.probe (a : Resolvent g N s X) (hs : 0<s) : Probe g N s X :=
  probeQuadrature hs a.positive (a.moment hs)

#print axioms Resolvent.probe

end Witness

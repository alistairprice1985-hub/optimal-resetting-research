import WitnessScale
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

/-- Survival along the slow arm. The scalar x is one for a start at
    the resetting point, or a positive distance from the attachment
    for the normalized input admittance. -/
structure Probe (g : Table R) (N : Nat) (s X : R) : Prop where
  positive : 0 < X
  data : ∃ (x : R) (I : Nat → (R → R) → R) (q e : R → R), 0 < x ∧
    (∀ t, 0≤t → x*e t ≤ X*q t) ∧
    (∀ f h, (∀ t, 0≤t → f t≤h t) → I N f ≤ I N h) ∧
    (∀ c f, I N (fun t => c*f t)=c*I N f) ∧
    I N q ≤ x*g N s ∧ 2*s*I 0 e=1 ∧
    (∀ i, i<N → 2*s*I (i+1) e=I i e)

theorem Probe.moment (h : Probe g N s X) (hs : 0<s) :
    1 ≤ X*(2*s)^(N+1)*g N s := by
  obtain ⟨x,I,q,e,p,b,v,l,u,d,r⟩ := h.data
  have t : ∀ i, i≤N → (2*s)^(i+1)*I i e=1 := by
    intro i
    induction i with
    | zero =>
      intro
      rw [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,d]
    | succ i ih =>
      intro k
      rw [Semiring.pow_succ,Semiring.mul_assoc,r i k,ih (by omega)]
  have a := v (fun t => x*e t) (fun t => X*q t) b
  rw [l,l] at a
  have z := le_trans a (mul_le_mul_of_nonneg_left u (le_of_lt h.positive))
  have y := mul_le_mul_of_nonneg_left z
    (High.pow_nn (show 0 ≤ 2*s by grind) (N+1))
  apply (mul_le_mul_iff_of_pos_left p).mp
  rw [show (2*s)^(N+1)*(x*I N e)=x*((2*s)^(N+1)*I N e) by grind,t N (by omega)] at y
  grind

theorem Probe.growth (h : Probe g N s X) (hs : 0<s) :
    2^N ≤ 2*X*scaled s s g N := by
  have p := mul_le_mul_of_nonneg_left (h.moment hs)
    (High.pow_nn (show (0:R)≤2 by grind) N)
  rw [Semiring.pow_succ] at p
  have e : (4*s)^N=2^N*(2*s)^N := by
    rw [←Moments.pow_mul_base,show 2*(2*s)=4*s by grind]
  unfold scaled
  rw [e]
  grind

/-- The admittance coefficient dominates the averaged survival
    coefficient. In the transfer equation the omitted correction
    is an integral of a positive kernel times signed coefficients
    of a hitting-time transform. -/
theorem probeArm {I : Nat → (R → R) → R} {q e : R → R}
    (px : 0<x) (p : 0<X) (b : ∀ t, 0≤t → x*e t ≤ X*q t)
    (v : ∀ f h, (∀ t, 0≤t → f t≤h t) → I N f ≤ I N h)
    (l : ∀ c f, I N (fun t => c*f t)=c*I N f)
    (u : ∃ (J : (R → R) → R) (w f : R → R),
      (∀ G, (∀ y, 0≤y → y≤x → 0≤G y) → 0≤J G) ∧
      (∀ y, 0≤y → y≤x → 0≤w y ∧ 0≤f y) ∧
      I N q=x*g N s-J (fun y => (x-y)*w y*f y))
    (a : 2*s*I 0 e=1) (r : ∀ i, i<N → 2*s*I (i+1) e=I i e) :
    Probe g N s X := by
  refine ⟨p,x,I,q,e,px,b,v,l,?_,a,r⟩
  obtain ⟨J,w,f,t,d,h⟩ := u
  have nn := t (fun y => (x-y)*w y*f y) (fun y z k =>
    mul_nonneg (mul_nonneg (by grind) (d y z k).1) (d y z k).2)
  rw [h]
  grind

#print axioms Probe.growth

end Witness

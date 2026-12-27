import RobustMiranda
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {Φ : (Nat → R) → R → R} {μ : (Nat → R) → Nat → R}
open Brouwer


/-- A selected list of strictly positive global minima, with a separating
    point strictly above the required relative barrier between each pair. -/
def Ridge (k : Nat) (q : R) (f : R → R) :=
  ∃ s : Nat → R,
    (∀ i, i<k → 0<s i ∧ ∀ r, 0≤r → f (s i)≤f r) ∧
    (∀ i j, i<j → j<k → s i<s j ∧
      ∃ x, s i<x ∧ x<s j ∧ q*f (s i)<f x)

namespace Scales
variable (p : Scales k b K q N Z)
include p

theorem ridge (d : Chart Z K k q A θ f) (tp : 0<T) (eq : 10*q*T=A)
    (lowest : ∀ i, i<k → Lowest Z K i f T) : Ridge k q f := by
  have q₀ := p.barrier
  have y := mul_le_mul_of_nonneg_right q₀ (le_of_lt tp)
  have high (r : R) (l : 0≤r) (a : Quiet Z K k θ r) : T<f r ∧ q*T<f r := by
    have := d.wall r l a;grind
  have edgeHigh (i : Nat) := high _ (le_of_lt (level_pos p.kp (p.pos i))) (p.edge θ i)
  have global (r : R) (h : 0≤r) : T≤f r := by
    by_cases z : ∃ i, i<k ∧ Within Z K i r
    · obtain ⟨i,w,⟨x,a⟩⟩ := z
      obtain ⟨_,_,_,_,m⟩ := lowest i w
      exact m r (le_of_lt x) (le_of_lt a)
    exact le_of_lt (high r h (fun i w m => False.elim (z ⟨i,w,m⟩))).1
  have choose (i : Nat) : ∃ x, i<k → Within Z K i x ∧ f x=T := by
    by_cases l : i<k
    · obtain ⟨r,u,v,t,_⟩ := lowest i l
      have := edgeHigh i
      have := edgeHigh (i+1)
      exact ⟨r,fun _ => ⟨by unfold Within;grind,t⟩⟩
    exact ⟨0,fun w => False.elim (l w)⟩
  let τ := fun i => Classical.choose (choose i)
  have pr (i : Nat) (h : i<k) : Within Z K i (τ i) ∧ f (τ i)=T :=
    Classical.choose_spec (choose i) h
  refine ⟨τ,?_,?_⟩
  · intro i l
    obtain ⟨z,e⟩ := pr i l
    rw [e]
    exact ⟨lt_trans (level_pos p.kp (p.pos i)) z.1,global⟩
  intro i j u v
  obtain ⟨z,e⟩ := pr i (by omega)
  have a := lt_of_le_of_lt (p.ordered (show i+1≤j by omega)) (pr j v).1.1
  exact ⟨lt_trans z.2 a,_,z.2,a,by rw [e];exact (edgeHigh (i+1)).2⟩

theorem harvest (hc : CompleteUnit R) (ap : 0<A)
    (chart : ∀ θ, Box k θ → Chart Z K k q A θ (Φ θ)) (v : Moving k Φ) :
    ∃ θ, Box k θ ∧ Ridge k q (Φ θ) := by
  have a : 0<10*q := by have := p.barrier;grind
  obtain ⟨T,tp,eq⟩ : ∃ T, 0<T ∧ 10*q*T=A := by
    refine ⟨(10*q)⁻¹*A,mul_pos (inv_pos_iff.mpr a) ap,?_⟩
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  obtain ⟨θ,l,z⟩ := p.tune hc chart v tp eq
  exact ⟨θ,l,p.ridge (chart θ l) tp eq z⟩
end Scales
#print axioms Scales.harvest
end Robust

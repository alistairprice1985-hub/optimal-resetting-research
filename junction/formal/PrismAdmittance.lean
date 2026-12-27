import PrismEnergy
import SpecComplex
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

structure Signal (K : R) (U : R → Jet R) (f : Map R) : Prop where
  realAxis : ∀ t,0<t → f (real t)=real (K⁻¹*(U (K⁻¹*t)).v)
  regular : ∀ n, Bridge.Family Slit n f
  size : ∀ z : C R,1≤4096*z.re →
    z.re^2*mag (f (z*z))≤9*(1+(mag z)^2)

theorem Load.agrees {s₀ : Short.RI.Segment ρ L K}
    (p : Load L K ρ U) (q : Solver s₀) (ht : 0<t) : (U t).v=q.model.rho t := by
  have e := p.force _ _ _ ht (q.leaf (le_of_lt ht) 1)
  rw [Semiring.mul_one,Semiring.mul_one] at e
  have y := congrArg (fun z => t⁻¹*z) e
  dsimp only at y
  rw [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.inv_mul_cancel (show t≠0 by grind),
    Semiring.one_mul,Semiring.one_mul] at y
  exact y.symm

theorem signal (p : Load L K ρ U) (k : 0<K) : ∃ f,Signal K U f := by
  have i := inv_pos_iff.mpr k
  rcases p.actual 1 zero_lt_one with ⟨l,_⟩|⟨v,q,_⟩
  · refine ⟨fun _ => real 0,?_,fun _ => (Bridge.Entire.const _).family,?_⟩
    · intro t ht
      rcases p.actual _ (mul_pos i ht) with ⟨_,g⟩|⟨a,_,_⟩
      · rw [g]; unfold High.zeroJ; dsimp; grind
      have := a.len; grind
    intro z _
    rw [magReal (le_refl _)]
    have := sq_nonneg (a:=mag z)
    grind
  refine ⟨(q.bridgeArm 0).response,?_,?_,?_⟩
  · intro t ht
    rw [q.bridgeReal _ (le_of_lt ht),p.agrees q (mul_pos i ht)]
  · intro n
    obtain ⟨_,u⟩ := q.bridgeTails (le_refl 0) n
    exact u.regular
  intro z h
  let r := 1+(mag z)^2
  have a := sq_nonneg (a:=mag z)
  have y : 1≤r := by unfold r; grind
  have w : 0<r := by grind
  have b := (q.bridgeModes (le_of_lt w)).half w z (by grind) (by grind)
  have u : (q.bridgeArm r).jet.v=K⁻¹*(U (K⁻¹*r)).v := by
    rw [p.agrees q (mul_pos i w)]; rfl
  rw [u] at b
  have c := (p.cap k w).2
  have d := mul_le_mul_of_nonneg_right y (sq_nonneg (a:=K⁻¹*(U (K⁻¹*r)).v))
  have e := sq_le (b:=(1:R)) zero_le_one
    (show (K⁻¹*(U (K⁻¹*r)).v)^2≤1^2 by grind)
  exact le_trans b (by have := mul_le_mul_of_nonneg_left e (show 0≤9*r by grind); grind)

#print axioms signal

end Prism

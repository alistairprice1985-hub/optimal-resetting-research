import PrismPivot
import PrismRadius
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
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable (w₃ : Panel w₁ w₂ K b c d e T T₁ T₂ U V s' g' h' l' x' y')
include w₃

variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

open Backdrop
open Witness (Size operator)
theorem Panel.correction (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (hk : 1≤K) (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3)
    (eq : Z^2=K*r) (hz : 1≤Z) (p : 0<a) (cut : 1024000*a^2=1) :
    ∃ f : Map R, (∀ x,0<x → f (real x)=real (operator (Witness.segment K S₀)
      (Moments.convolution U₀ Y₀) x)) ∧ (∀ z,Slit z → ∀ n,Germ n f z) ∧
      ∀ z : Bridge.C R,a≤4*z.re → mag z≤2*Z →
        mag (f (z*z))≤(2^80)^100*(1+mag z)^100 := by
  obtain ⟨F,h,t⟩ := toGood w₃.path.twice
  obtain ⟨G,q,u⟩ := toGood w₃.twice
  obtain ⟨v,y⟩ := w₃.bounds p₀ hc (by grind) hr w j eq
  rw [←h] at v
  rw [←q] at y
  refine ⟨Backdrop.op F G,?_,fun z l n => (t _ l).op (u _ l) n,?_⟩
  · intro z l
    exact realOp (fun _ g => t _ (Or.inl g)) (fun _ g => u _ (Or.inl g))
      (fun _ g => by rw [h]; exact w₃.spine t₀ hk g)
      (fun _ g => by rw [q]; exact w₃.junction t₀ g)
      (Witness.segmentLadder hk (t₀.path _)) (Witness.multiply (t₀.turn _) (t₀.arm _)) l
  intro z x r'
  let B := 2^80*(1+mag z)
  have l : 2≤B := by unfold B; have := magNN z; grind
  obtain ⟨s,d,_⟩ := v.derivatives t hc hz p cut x r' (show B=_ from rfl)
  obtain ⟨_,e,g⟩ := y.derivatives u hc hz p cut x r' (show B=_ from rfl)
  have w' := ((s.times g).up l (show 38≤39 by omega)).sum l (((Size.two l).times d).times e)
  have z' := w'.up l (show 40≤100 by omega)
  unfold Size at z'
  rw [Semiring.mul_one] at z'
  rw [←Moments.pow_mul_base]
  exact z'

#print axioms Panel.correction

end Prism

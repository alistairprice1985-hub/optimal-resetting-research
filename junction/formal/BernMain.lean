import BernApprox
import BernParameter

/-!
Bernstein smoothing of a family of regulated speeds on one fixed segment.
The degree is chosen before the parameter space and family. We use n+1
equal cells and differentiate the degree n+1 Bernstein polynomial of primitive
samples. The speed polynomial has degree at most n. Its integral agrees
exactly at both endpoints. UniformOn is continuity at each parameter,
uniform in the spatial coordinate. The two uniform estimates do not
require any regularity of the speeds in the parameter beyond pointwise
continuity of the primitives.
-/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}


open Brouwer

theorem family (hc : CompleteUnit R) (hx : 0<X) (hk : 0<K) (hh : 0<h) :
    ∃ n : Nat, ∀ {m : Nat} {A : (Nat → R) → Prop} {W : (Nat → R) → R → R},
      (∀ u, A u → Segment (W u) X K) →
      (∀ x, Inside X x → Scalar m A (fun u => I (W u) x)) →
      UniformOn m A X (fun u => smooth n X (W u)) ∧
      UniformOn m A X (fun u => I (smooth n X (W u))) ∧
      ∀ u, A u →
      Segment (smooth n X (W u)) X K ∧ Polynomial (smooth n X (W u)) ∧
      I (smooth n X (W u)) X=I (W u) X ∧ ∀ x, Inside X x →
      -h≤I (W u) x-I (smooth n X (W u)) x ∧ I (W u) x-I (smooth n X (W u)) x≤h := by
  obtain ⟨n,q⟩ := choose hc hx hk hh
  exact ⟨n,fun {_ _ _} p s => ⟨speed hx s n, integral hx p s n,fun u a => q _ (p u a)⟩⟩

#print axioms family
#print axioms squared
end Bern


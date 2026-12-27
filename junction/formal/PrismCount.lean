import PrismLow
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

open Bridge DiskProof
variable {τ : Nat → R}

def Inputs [Euclidean R] (w₁ w₂ : R → R) (d e r K Z A D : R)
    (m : Table R) (n : Nat) :=
  ∃ q, Reference q (Z^2) (m 0 r) ∧ Raw q (Z^2) n ∧
    (∀ t, 0<t → Bridge.mean q (real (K*t))=real (m 0 t)) ∧
    (Blocks q A D ∨ Detection w₁ w₂ d e K Z A D m n)

theorem certified (hc : CompleteUnit R) (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D)
    (model : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (roots : Moments.Roots (Moments.Stationary m) n t τ)
    (input : ∀ [Euclidean R], ∀ r Z, 0<r → 1≤K*r → r≤288 → 2*(φ₁ r+φ₂ r)=3 →
      Z^2=K*r → 1≤Z → Inputs w₁ w₂ d e r K Z A D m n) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  obtain ⟨metric⟩ := metric hc
  letI : Euclidean R := metric
  have k : 0 < K := by grind
  have one : 1 ≤ A := by grind
  have der := model.solution.2 (n+1)
  obtain ⟨r,p,l,h,e,high⟩ := model.high hc hk
  have q : K*r ≤ (K*r)^2 := by
    have := mul_le_mul_of_nonneg_left l (show 0 ≤ K*r by grind)
    grind
  obtain ⟨Z,hz,_,eq⟩ := Count.root_interval hc (a:=(1:R)) zero_lt_one l (by grind) q
  have ub : Z^2 ≤ 384*K := by
    have := mul_le_mul_of_nonneg_left h (le_of_lt k)
    grind
  have rates : Moments.Roots (Moments.Stationary m) n r τ := by
    refine ⟨?_,roots.mono,roots.vanish⟩
    intro i hi
    refine ⟨(roots.range i hi).1,?_⟩
    have val := roots.zero hi
    change m 1 (τ i) = 0 at val
    by_cases g : r ≤ τ i
    · have w : 0 < -(m 1 (τ i)) := (high _ g).2.2
      rw [val] at w
      grind
    grind
  have z : 0 < Z := by grind
  obtain ⟨pm,sl,_⟩ := high r (le_refl _)
  change 0 < m 0 r at pm
  obtain ⟨_,ref,raw,value,branch⟩ := input r Z p l h e eq hz
  obtain ⟨f,a⟩ := raw.path k der value
  have o := a.outer k pm eq z p ref
  have v := a.normal k pm eq z sl
  have tan := o.tangent hc z pm v
  have endp : K*r ≤ Z^2 := by rw [eq]; exact le_refl _
  rcases branch with g|slow
  · have w := raw.gapped hc a ref pm o one g
    have gap := w.gap hc k z pm ha der o tan v rates endp
    exact Count.upper hc hk hz ub endp one hd der rates (Or.inl (gap.gap hc))
  exact (model.long hc hk ha hd slow).bound hc hk ha hd endp der rates o tan ub

#print axioms certified

end Prism

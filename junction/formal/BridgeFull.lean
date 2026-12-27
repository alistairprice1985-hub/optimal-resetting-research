import BridgeModel
import BridgeLong
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {m : Nat → R → R} {u ν : Nat → R} {φ : R → R}

def AtScale [Euclidean R] (m : Nat → R → R) (n : Nat) (r K Z A D : R) :=
  ∃ q, Reference q (Z^2) (m 0 r) ∧ Raw q (Z^2) n ∧
    (∀ b, 0 < b → mean q (real (K*b))=real (m 0 b)) ∧
    (Blocks q A D ∨ Long m n K Z A D)

/-- Conditional Y-junction upper bound from transfer, spectral and
    regularity data. No zero count, Jensen, Blaschke, Cauchy estimate,
    pole-cleared extension or spectral dimension bound is assumed.
    A may absorb the reciprocal of any fixed small anchor scale. -/
theorem full (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 12800 ≤ A) (hd : 1 ≤ D)
    (s : SpectrumData K ν φ) (path : ∀ r, 0 < r → RealData m r (φ r))
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (input : ∀ [Euclidean R], ∀ r Z, 0 < r → 1 ≤ K*r → r ≤ 384 → 2*φ r = 3 →
      Z^2 = K*r → 1 ≤ Z → AtScale m n r K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  obtain ⟨metric⟩ := metric hc
  letI : Euclidean R := metric
  have k : 0 < K := by grind
  have one : 1 ≤ A := by grind
  obtain ⟨r,p,l,h,e,high⟩ := High.highRates hc hk (s.spectrum k)
    (M:=jet m) (fun r p => (path r p).transfer p)
  have q : K*r ≤ (K*r)^2 := by
    have := mul_le_mul_of_nonneg_left l (show 0 ≤ K*r by grind)
    grind
  obtain ⟨Z,hz,_,eq⟩ := Count.root_interval hc (a:=(1:R)) zero_lt_one l (by grind) q
  have ub : Z^2 ≤ 384*K := by
    have := mul_le_mul_of_nonneg_left h (le_of_lt k)
    grind
  have rates : Moments.Roots (Moments.Stationary m) n r u := by
    refine ⟨?_,roots.mono,roots.vanish⟩
    intro i hi
    refine ⟨(roots.range i hi).1,?_⟩
    have val := roots.zero hi
    change m 1 (u i) = 0 at val
    by_cases g : r ≤ u i
    · have w : 0 < -(m 1 (u i)) := (high _ g).2.2
      rw [val] at w
      grind
    grind
  have z : 0 < Z := by grind
  obtain ⟨pm,sl,_⟩ := high r (le_refl _)
  change 0 < m 0 r at pm
  obtain ⟨model,ref,raw,value,branch⟩ := input r Z p l h e eq hz
  obtain ⟨f,a⟩ := raw.path k d value
  have o := a.outer k pm eq z p ref
  have v := a.normal k pm eq z sl
  have tan := o.tangent hc z pm v
  have endp : K*r ≤ Z^2 := by rw [eq]; exact le_refl _
  rcases branch with g|slow
  · have w := raw.gapped hc a ref pm o one g
    have gap := w.gap hc k z pm ha d o tan v rates endp
    exact Count.upper hc hk hz ub endp one hd d rates (Or.inl (gap.gap hc))
  exact slow.bound hc hk ha hd endp d rates o tan ub

#print axioms full

end Bridge

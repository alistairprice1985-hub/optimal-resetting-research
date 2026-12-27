import PrismMain
import PrismUpper
import MeshSelect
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

theorem counted (hc : CompleteUnit R) (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D)
    (model : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (roots : Moments.Roots (Moments.Stationary m) n t τ)
    (input : ∀ [Euclidean R], ∀ r Z, 0<r → 1≤K*r → r≤288 → 2*(φ₁ r+φ₂ r)=3 →
      Z^2=K*r → 1≤Z → AtScale m n r K Z A D) :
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
  exact slow.bound hc hk ha hd endp der rates o tan ub



theorem unitRoot (hc : CompleteUnit R) (l : 0<L) : ∃ x : R,0<x ∧ L*x^2=1 := by
  obtain ⟨x,p,t⟩ := positiveRoot hc (inv_pos_iff.mpr l)
  exact ⟨_,p,by rw [t,Field.mul_inv_cancel (by grind)]⟩

theorem casesBound (hc : CompleteUnit R) (hk : 1≤K) (ha : 12800≤A)
    (hd : 1+(k:R)≤D) (i : Allowed d K k) (i' : Allowed e K k)
    (model : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (roots : Moments.Roots (Moments.Stationary m) n t τ)
    (remote : ∀ [Euclidean R], ∀ r Z a : R, 0<r → 1≤K*r → 2*(φ₁ r+φ₂ r)=3 →
      Z^2=K*r → 1≤Z → 1≤D → ((k+13:Nat):R)≤A*D → 0<a → 1024000*a^2=1 →
      ¬Mode d (K⁻¹*(32*a^2)) w₁ → Mode e (K⁻¹*a^2) w₂ → Bridge.Long m n K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  have v := Moments.cast_nn (R:=R) k
  have g : 1≤D := by grind
  have f : ((k+13:Nat):R)≤A*D := by
    have := mul_le_mul_of_nonneg_right ha (show 0≤D by grind)
    rw [Semiring.natCast_add]; grind
  apply counted hc hk ha g model roots
  intro _ r Z hr w _ j eq hz
  obtain ⟨a,l,b⟩ := unitRoot hc (show (0:R)<1024000 by grind)
  obtain ⟨x,y,u,t,s⟩ := resolve hc hk ha hd model.behind model.other hr n i i' b
    (show (32000:R)*(32*a^2)=1 by grind)
  obtain ⟨q,k₁,k₂,m₁,m₂,m₃⟩ := road model hc (by grind) hr j u t
  refine ⟨q,by rw [eq]; exact m₁,by rw [eq]; exact m₂,m₃,?_⟩
  rcases s with t|z|⟨z,l'⟩
  · exact Or.inl (t q k₁ k₂)
  · obtain ⟨v,p,t⟩ := positiveRoot hc (show (0:R)<32*a^2 by grind)
    rw [←t] at z
    exact Or.inr (model.main hc hk hr w j eq hz ha g i f p (by grind) z n)
  exact Or.inr (remote _ _ _ hr w j eq hz g f l b z l')

#print axioms casesBound

end Prism

import PrismArc
import PrismPanel
import PrismBand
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

open Witness (Size)
theorem Panel.bounds (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3)
    (eq : Z^2=K*r) : Band Z 9 s' ∧ Band Z 27 (extra g' h' l' x' y') := by
  constructor
  · intro z _ q A y v
    rw [eq] at q
    have h := w₃.path.growth (z*z)
    rw [Semiring.one_mul] at h
    exact le_trans h (p₀.disk hc k hr w j (magNN _) q y v).2.1
  intro z i q A y v
  rw [eq] at q
  let t := mag (z*z)
  have l := magNN (z*z)
  obtain ⟨s,hs,u,e₀,a,g,o⟩ := budgets k w l q
  have h := p₀.solution.1
  obtain ⟨d,hc₁,m,_⟩ := h.lengths
  have b₀ := h.ceiling.1
  have := p₀.first.nonneg hc hr
  have := p₀.second.nonneg hc hr
  obtain ⟨b₁,b₂⟩ := sectionGrowth p₀.first hc (by grind)
    (fun _ e => b₀ _ ⟨e.1,by have := e.2; grind⟩) hr hs u e₀ (by grind) a g (by grind) o
  have b₃ := arc p₀.second hc hc₁ (by grind)
    (fun _ e => b₀ _ ⟨by have := e.1; grind,by have := e.2; grind⟩) hr hs u e₀
      (by grind) a g (by grind) o
  have δ : 2≤A := by grind
  have f : 2^68*(1+2*t)^4≤A^9 := by
    have : 0≤t := l
    have h := Count.product (show (0:R)≤2^68 by grind)
      (High.pow_nn (show 0≤1+2*t by grind) 4) (show 2^68≤A by grind)
      (Moments.pow_le (show 0<1+2*t by grind) v 4)
    rw [Moments.pow_mul_exp] at h
    change _≤A*A^8 at h
    rw [show A^9=A*A^8 by grind]; exact h

  have b : Size A 9 1 (g' (z*z)) := by
    have d := w₃.cosine.growth (z*z)
    rw [Semiring.one_mul] at d
    unfold Size; rw [Semiring.mul_one]; exact le_trans d (le_trans b₁.2 f)
  have c : Size A 9 1 (h' (z*z)) := by
    have d := w₃.sine.growth (z*z)
    rw [Semiring.one_mul] at d
    unfold Size; rw [Semiring.mul_one]; exact le_trans d (le_trans b₂.2 f)
  have d : Size A 9 1 (l' (z*z)) := by
    unfold Size; rw [Semiring.mul_one]; exact le_trans (w₃.short.growth _) (le_trans b₃ f)
  have e : Size A 2 1 (z*z) := by unfold Size; grind
  have g := (e.times c).times (w₃.back.bound y i v)
  have j := (((b.up δ (show 9≤14 by omega)).sum δ g).times d).times (w₃.side.bound y i v)
  unfold Size at j
  rw [Semiring.mul_one] at j
  exact j

#print axioms Panel.bounds

end Prism

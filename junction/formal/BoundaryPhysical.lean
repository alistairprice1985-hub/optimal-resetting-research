import BoundaryFamily
import OpticMass
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

theorem scaledI (p : Segment w L K) (q : Segment (physical b w) X Y) (i : 0<b)
    (e : b*X=L) (h : Inside X x) : I (physical b w) x=b*I w (b*x) := by
  have hc := p.complete
  have s := (expandPr hc (Pr.primitive p.speed.variation hc) i e).scale hc b
  have j := s.delta (Pr.primitive q.speed.variation hc) hc (le_refl _) h.1 h.2
    (by intro z _ _;unfold physical;grind)
  rw [Semiring.mul_zero,p.speed.variation.zero hc (le_of_lt p.len),
    q.speed.variation.zero hc (le_of_lt q.len)] at j
  grind

variable {A₀ : (Nat → R) → Prop} {W : (Nat → R) → R → R}
theorem scaledFamily (i : 0<b) (e : b*X=L)
    (p : ∀ u, A₀ u → Segment (W u) L K)
    (q : ∀ u, A₀ u → Segment (physical b (W u)) X Y)
    (s : ∀ x, Inside L x → Scalar m A₀ (fun u => I (W u) x))
    (j : Inside X x) :
    Scalar m A₀ (fun u => I (physical b (W u)) x) := by
  have l : Inside L (b*x) := ⟨mul_nonneg (le_of_lt i) j.1,by
    rw [←e];exact mul_le_mul_of_nonneg_left j.2 (le_of_lt i)⟩
  have z:=(Scalar.const b).mul (s _ l)
  intro u a h k
  obtain ⟨d,v,t⟩:=z u a h k
  refine ⟨d,v,?_⟩
  intro w c m
  dsimp only
  rw [scaledI (p u a) (q u a) i e j,scaledI (p w c) (q w c) i e j]
  exact t w c m

theorem fitting (k : 0<K) (t : 0<e) (l : 1≤L) (X : R) :
    ∃ y, Envelope L X K y e ∧ y≤1 := by
  obtain ⟨u,j,h⟩:=Lattice.shrink t ((L+1)*modulus (L^2) K X)
  obtain ⟨v,vp,r,m⟩:=smaller j (zero_lt_one (R:=R))
  exact ⟨v,⟨l,k,vp,by rw [Semiring.mul_assoc];exact h v vp (le_of_lt r)⟩,le_of_lt m⟩

#print axioms scaledFamily
#print axioms fitting
end Boundary

end Optical.Taper

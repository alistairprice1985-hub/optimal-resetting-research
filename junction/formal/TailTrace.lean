import TailCauchy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

theorem tailAxis (hk : 0<K)
    (an : ∀ z, Slit z → Analytic (n+3) f f₁ z)
    (lad : Moments.Ladder m (n+1))
    (eq : ∀ v,0<v → f (real (K*v))=real (m 0 v-Q)) :
    ∀ v,0<v → real K*f₁ (real (K*v))=real (-(m 1 v)) := by
  apply scaledRestriction (f:=fun z=>f z+real Q) hk _ lad
  · intro z p
    rw [eq z p]
    apply Bridge.ext <;> simp <;> grind
  intro z p
  have i := (an z p).diff.add (Deriv.const (real Q))
  rw [zeroAdd] at i
  exact i

theorem tailAxisValue (hk : 0<K)
    (axis : ∀ v,0<v → real K*f₁ (real (K*v))=real (-(m 1 v)))
    (p : 0<x) (e : x^2=K*t) :
    K^2*sq (scaledTail δ f₁) x 0=(δ^2*m 1 t)^2 := by
  have ht : 0<t := (mul_lt_mul_iff_of_pos_left hk).mp (by
    have := square p;rw [←e];grind)
  have a := congrArg sqn (axis t ht)
  rw [sqnMul,sqnReal,sqnReal] at a
  change K^2*sqn (real (δ^2)*f₁ (real x*real x))=_
  rw [show real x*real x=real (K*t) by apply Bridge.ext <;>simp<;>grind,
    sqnMul,sqnReal]
  grind

theorem tailTrace (hk : 0<K) (dp : 0<δ)
    (d₁ : Count.Disk Z w w 0 r)
    (an : ∀ z, Slit z → Analytic (n+3) f f₁ z)
    (axis : ∀ v,0<v → real K*f₁ (real (K*v))=real (-(m 1 v))) :
    Traced (sq (scaledTail δ f₁)) (m 1) K Z r n := by
  constructor
  · intro x y e
    have h := (an _ (slitSq (u:=C.mk x y) (diskRegion d₁ (le_of_lt e)).1)).regular
    exact ((Germ.const (real (δ^2))).mul
      (h.comp (g:=fun z => z*z) (Germ.id.mul Germ.id))).taylor
  intro x px _
  refine ⟨1,(K^2)⁻¹*(δ^2)^2,zero_lt_one,
    mul_pos (inv_pos_iff.mpr (square hk)) (square (square dp)),?_⟩
  intro X b h _ v
  apply (mul_le_mul_iff_of_pos_left (square hk)).mp
  rw [tailAxisValue hk axis (by grind) v]
  have := Field.mul_inv_cancel (show K^2≠0 by have := square hk;grind)
  rw [←Semiring.mul_assoc,←Semiring.mul_assoc,this,Semiring.one_mul,Moments.pow_mul_base]
  exact le_refl _

#print axioms tailAxis
#print axioms tailTrace

end Horizon
end Prism

import SwitchUniform
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}


def peak (xs : List (Site R)) (τ H : R) (X : Nat → R) (r : R) :=
  lost τ H r+wave xs X r

structure FitsAt (V : (Nat → R) → R → R → R) (xs : List (Site R)) (τ H t : R)
    (G : FieldFn R) : Prop where
  tp : 0<t
  top : t≤1
  tau : 0<τ
  zero : ∀ X, Cube X → ∀ c, 0<c → V X c 0=0
  eq : ∀ X, Cube X → ∀ c, 0<c → ∀ r, 0≤r →
    V X c r*(1+t*c*r)=peak xs τ H X r-c*r+t*G t X r

def Local (G : FieldFn R) (t : R) (j : Site R) :=
  ∃ δ, 100000*δ ≤ j.mass ∧ 100000*δ ≤ j.c*j.cut ∧
       BoundsAt (fun t X r => t*G t X r) δ t

namespace FitsAt
variable (g : FitsAt V (assembly ys j xs) τ H t G) (u : Slice j ys xs H τ T)
include g u

theorem denom0 (l : 0≤r) : 1≤1+t*j.c*r := by
  have := mul_nonneg (le_of_lt (mul_pos g.tp u.head.cp)) l; grind

theorem denom1 (l : 0≤r) (m : r≤4*j.a) : 1+t*j.c*r≤10 := by
  have := mul_le_mul_of_nonneg_left m (le_of_lt u.head.cp)
  have := mul_le_mul_of_nonneg_right g.top (mul_nonneg (le_of_lt u.head.cp) l)
  have := u.charge; unfold Site.mass at *; grind

theorem identity (v : Cube X) (l : 0≤r) :
    V X j.c r*(1+t*j.c*r)=lost τ H r + wave ys X r+wave xs X r +
       θ X j*bump j r-j.c*r+t*G t X r := by
  rw [g.eq _ v _ u.head.cp _ l,peak,splitWave]; grind

variable (q : Local G t j)
include q

theorem drop (v : Cube X) (l : j.cut<r) (m : T r)
    (b : 6*(θ X j*bump j r)≤5*j.c*r) : V X j.c r≤V X j.c 0 := by
  obtain ⟨δ,_,d,h⟩ := q
  have p := le_of_lt (lt_trans u.head.dp l)
  have e := h.value X v r p; unfold Box at e
  have a := lostBounds g.tau u.hn p
  have := u.delta v p a.1 a.2
  have := u.pen l m
  have := mul_lt_mul_of_pos_left l u.head.cp
  have := mul_nonneg (le_of_lt u.head.cp) p
  have := g.identity u v p
  rw [g.zero _ v _ u.head.cp]
  apply (mul_le_mul_iff_of_pos_right (show 0<1+t*j.c*r by have := g.denom0 u p; grind)).mp
  grind

theorem start (v : Cube X) (l : 0≤r) (m : r≤j.cut) : 100*V X j.c r ≤ j.mass := by
  obtain ⟨δ,d,_,h⟩ := q
  have a := lostBounds g.tau u.hn l
  have := u.localError v l (by have := u.head.small; have := u.head.dp; grind) a.1 a.2
  have := u.slopeSmall l m
  have := mul_le_mul_of_nonneg_right (v.amp j).2 (bumpNN u.head.toValid l)
  have := g.identity u v l
  have := mul_nonneg (le_of_lt u.head.cp) l
  have := u.head.mp
  have := mul_le_mul_of_nonneg_right (g.denom0 u l) (le_of_lt u.head.mp)
  have e := h.value X v r l; unfold Box at e
  apply (mul_le_mul_iff_of_pos_right (show 0<1+t*j.c*r by have := g.denom0 u l; grind)).mp
  grind

theorem endValue (v : Cube X) (l : X j.id=1) : j.mass ≤ 100*V X j.c j.a := by
  obtain ⟨δ,d,_,h⟩ := q
  have p := le_of_lt u.head.ap
  have a := lostBounds g.tau u.hn p
  have := u.delta v p a.1 a.2
  have k := g.identity u v p
  rw [show θ X j=5 by unfold θ; rw [l]; grind] at k
  have := bumpPeak u.head.toValid
  have := u.head.mp
  have := mul_le_mul_of_nonneg_right (g.denom1 u p (by grind)) (le_of_lt u.head.mp)
  have e := h.value X v j.a p; unfold Box at e
  apply (mul_le_mul_iff_of_pos_right (show 0<1+t*j.c*j.a by have := g.denom0 u p; grind)).mp
  unfold Site.mass at *; grind
end FitsAt
#print axioms FitsAt.endValue
end Path
end Switch.Design

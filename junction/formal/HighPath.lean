import HighLog
import HighAnchor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

variable {f g P S V W : Nat → R → R} {u v : Block R}

/-- f consists of ordinary Taylor coefficients. It is either zero
    identically or a nonnegative multiple of a normalized product or
    its first divided difference. In the latter case x refers to the
    parent product's jet, so that P uses C's logarithmic derivative. -/
def Representation (r : R) (x : Jet R) (f : Nat → R → R) :=
  (∀ j t, 0 ≤ t → f j t = 0) ∨
  ∃ (w : Nat → R) (g h : Nat → R → R) (c : R),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ Expansion (coef w) g ∧
    0 < x.v ∧ x.d * g 0 r = x.v * g 1 r ∧
    Family w h ∧ 0 ≤ c ∧ ∀ j t, 0 ≤ t → f j t = c*h j t

structure Control (r : R) (f : Nat → R → R) : Prop where
  nn : ∀ j t, 0 ≤ t → 0 ≤ f j t
  near : ∀ j t, 0 ≤ t → t ≤ 9*r → f j t ≤ 2^64*f j r
  poly : ∀ j s t, 0 ≤ s → 0 ≤ t → t ≤ 4*r → f j t ≤ 2^64*(1+t)^8*f j s

theorem Representation.control (hr : 0 ≤ r) (rep : Representation r x f)
    (up : AtMost r a x) (q : a ≤ 4) : Control r f := by
  rcases rep with zero|⟨w,g,h,c,p,e,xp,eq,fam,z,id⟩
  · refine ⟨?_,?_,?_⟩
    · intro j t ht; rw [zero j t ht]; grind
    · intro j t ht _; rw [zero j t ht,zero j r hr]; grind
    intro j s t hs ht _; rw [zero j t ht,zero j s hs]; grind
  have nn : ∀ i, 0 ≤ w i := fun i => (p i).1
  have d := massOfJet nn hr e xp eq up q
  refine ⟨?_,?_,?_⟩
  · intro j t ht
    rw [id j t ht]
    apply mul_nonneg z
    rcases fam with l|l
    · exact le_trans (coef_nn nn ht 0 j) ((l t ht j).1 0)
    exact le_trans (diff_nn nn ht 0 j) ((l t ht j).1 0)
  · intro j t ht l
    rw [id j t ht,id j r hr]
    have := mul_le_mul_of_nonneg_left (fixed nn hr ht l d fam j) z
    grind
  intro j s t hs ht l
  rw [id j t ht,id j s hs]
  exact le_trans (mul_le_mul_of_nonneg_left (polynomial p hr ht hs l d fam j) z)
    (by rw [←Semiring.mul_assoc,CommSemiring.mul_comm c,Semiring.mul_assoc]; exact le_refl _)

theorem pathGrowth (hr : 0 ≤ r) (hu : Valid r a u) (hv : Valid r b v)
    (cut : 2*(a+b) = 3) (p : Representation r (fullC u v) P)
    (s : Representation r (fullS u v) S) (l : Representation r (via u v) V)
    (w : Representation r (both u v) W) :
    Control r P ∧ Control r S ∧ Control r V ∧ Control r W := by
  have e := path hr hu hv
  exact ⟨p.control hr e.cu (by grind),s.control hr e.su (by grind),
    l.control hr e.vu (by grind),w.control hr e.wu (by grind)⟩

#print axioms pathGrowth

end High

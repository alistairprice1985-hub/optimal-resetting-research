import WitnessMatch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {f g : Map R} {m : Table R}

theorem region (hs : 0<s) (z : C R) (l : sqn (z-real s) ≤ (12*s)^2) :
    mag z ≤ 13*s := by
  have t : mag (z-real s) ≤ 12*s := sq_le (by grind) (by rw [magSq]; exact l)
  have a := magAdd (z-real s) (real s)
  rw [show z-real s+real s=z by apply Bridge.ext <;> simp <;> grind,
    magReal (le_of_lt hs)] at a
  grind

structure Shape (f : Map R) (s : R) (N : Nat) : Prop where
  smooth : ∀ z, mag z ≤ 13*s → Germ (N+3) f z

theorem shapeEntire (h : Entire f) : Shape f s N := by
  obtain ⟨_,a⟩ := h
  exact ⟨fun z _ => (a _ z).primal⟩

theorem Shape.sub (h : Shape f s N) (t : Shape g s N) :
    Shape (fun z => f z-g z) s N := ⟨fun z l => (h.smooth z l).sub (t.smooth z l)⟩

theorem Shape.add (h : Shape f s N) (t : Shape g s N) :
    Shape (fun z => f z+g z) s N := ⟨fun z l => (h.smooth z l).add (t.smooth z l)⟩

theorem Shape.mul (h : Shape f s N) (t : Shape g s N) :
    Shape (fun z => f z*g z) s N := ⟨fun z l => (h.smooth z l).mul (t.smooth z l)⟩

theorem Shape.wide (h : Shape f s N) (hc : CompleteUnit R) (hs : 0<s)
    (d : Moments.Ladder m (N+1)) (e : ∀ x, 0<x → (f (real x)).re=m 0 x)
    (v : ∀ z, mag z ≤ 13*s → mag (f z) ≤ B) : Wide s N (scaled s 1 m) B :=
  ⟨f,realCoefficients hc hs d e
      (h.smooth _ (by rw [magReal (le_of_lt hs)]; grind)),
    fun z l => (h.smooth z (region hs z l)).cut (by omega),
    fun z l => v z (region hs z l)⟩

theorem Shape.close (h : Shape f s N) (hc : CompleteUnit R) (hs : 0<s)
    (d : Moments.Ladder m (N+1)) (e : ∀ x, 0<x → (f (real x)).re=m 0 x)
    (v : ∀ z, mag z ≤ 13*s → 16*mag (f z-real 1) ≤ 1) :
    CloseOne s N (scaled s 1 m) := by
  have p : (0:R)<16 := by grind
  have l := Field.mul_inv_cancel (show (16:R)≠0 by grind)
  refine ⟨(16:R)⁻¹,by grind,?_⟩
  rw [←diffOneOffset]
  apply (h.sub (shapeEntire (Entire.const (real 1)))).wide hc hs (diffOneLadder d)
  · intro x px
    rw [subRe,e x px,realRe,diffOne]
  intro z k
  apply (mul_le_mul_iff_of_pos_left p).mp
  rw [l]
  exact v _ k

structure Major (f : Map R) (T B : R) : Prop where
  series : ∃ u, PositiveExpansion f u ∧ u 0 T≤B

theorem Major.bound (h : Major f t B) (z : C R) (l : mag z ≤ t) :
    mag (f z) ≤ B := by
  obtain ⟨u,p,q⟩ := h.series
  refine le_trans (p.bound z) (le_trans ?_ q)
  obtain ⟨a,e,w,_⟩ := p.data
  apply (w _ (magNN z)).2
  intro n
  exact le_trans (Count.sum_mono (fun i _ =>
    mul_le_mul_of_nonneg_left (powWeak (magNN z) l i) (e i)))
      ((w t (le_trans (magNN z) l)).1 n)

#print axioms Shape.close

end Witness

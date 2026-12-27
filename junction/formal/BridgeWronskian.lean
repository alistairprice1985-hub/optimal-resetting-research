import BridgeOuter
import BridgeClear
import BridgeUnique
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {M : R} {m : Nat → R → R}
variable {J dJ f g dg : Map R} {u : C R}

def Slit (z : C R) := 0 < z.re ∨ z.im ≠ 0

theorem slitOpen (l : Slit u) : At u Slit := by
  rcases l with h|h
  · exact Near.imp (Cont.real (y:=u.im) |>.lower h) (fun _ _ p => Or.inl p)
  by_cases a : 0 < u.im
  · exact Near.imp (Cont.imag (x:=u.re) |>.lower a) (fun _ _ p => Or.inr (by grind))
  have b : u.im < 0 := by grind
  exact Near.imp (Cont.imag (x:=u.re) |>.upper b) (fun _ _ p => Or.inr (by grind))

theorem slitSq (h : 0 < u.re) : Slit (u*u) := by
  unfold Slit
  simp only [mulRe,mulIm]
  by_cases e : u.im=0
  · have := mul_pos h h
    exact Or.inl (by rw [e]; grind)
  by_cases v : 0 < u.im
  · have := mul_pos h v; exact Or.inr (by grind)
  have := mul_pos h (show 0 < -u.im by grind)
  exact Or.inr (by grind)

structure Lift (q : Model R) (g J dJ : Map R) (n : Nat) (t : R) : Prop where
  regular : ∀ z, mag z < 90*t^2 → Analytic (n+3) J dJ z
  eq : ∀ z, Slit z → J z=g z*mean q z

def W (Z M : R) (g dg J dJ : Map R) : Map R :=
  fun z => real (Z^2*M⁻¹)*(g (z*z)*dJ (z*z)-dg (z*z)*J (z*z))

theorem liftAlg (a b f h c : C R) :
    c*(a*(a*h+b*f)-b*(a*f))=a*a*(c*h) := by
  apply ext <;> simp <;> grind

theorem Lift.eqW (l : Lift q g J dJ n t) (a : Path q f m n K)
    (h : ∀ z, Analytic (n+3) g dg z) (px : 0 < u.re)
    (sz : mag (u*u) < 90*t^2) (Z M : R) :
    W Z M g dg J dJ u = g (u*u)*g (u*u)*H Z M f u := by
  have e : At (u*u) (fun z => J z=g z*mean q z) :=
    (slitOpen (slitSq px)).imp l.eq
  have d := (l.regular _ sz).diff.unique ((h _).diff.mul (a.smooth _ px).diff) e
  unfold W H
  rw [d,e.here]
  exact liftAlg _ _ _ _ _

theorem Lift.germ (l : Lift q g J dJ n t) (h : ∀ z, Analytic (n+3) g dg z)
    (sz : mag (u*u) < 90*t^2) (Z M : R) :
    Germ (n+3) (W Z M g dg J dJ) u := by
  have a := h (u*u)
  have b := l.regular _ sz
  have d := (a.primal.mul b.regular).sub (a.regular.mul b.primal)
  exact (Germ.const _).mul (d.comp (g:=fun z => z*z) (Germ.id.mul Germ.id))

theorem sqWithin (ht : 0 < t) (s : rad 0 x y ≤ (8*t)^2) :
    mag (C.mk x y*C.mk x y) < 90*t^2 := by
  rw [magMul,show mag (C.mk x y)*mag (C.mk x y)=mag (C.mk x y)^2 by grind,magRad]
  have := square ht
  grind

theorem nearSmall (ht : 0 < t) (s : 16*rad t x y ≤ t^2) :
    0 < x ∧ rad 0 x y ≤ (8*t)^2 := by
  have v := sq_nonneg (a:=y)
  unfold rad at *
  have a : 3*t ≤ 4*x := (mul_le_mul_iff_of_pos_left ht).mp (by
    have := sq_nonneg (a:=4*x-3*t)
    grind)
  have b : 4*x ≤ 5*t := (mul_le_mul_iff_of_pos_left ht).mp (by
    have := sq_nonneg (a:=4*x-5*t)
    grind)
  have h := mul_le_mul_of_nonneg_left b (show 0 ≤ t by grind)
  have := square ht
  grind

#print axioms Lift.eqW

end Bridge

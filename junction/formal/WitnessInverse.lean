import BridgeFull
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

variable {f g : Map R} {u v' : C R}

def recip (z : C R) : C R := ⟨z.re*(sqn z)⁻¹,(-z.im)*(sqn z)⁻¹⟩

theorem recipMul (h : 0 < sqn u) : u*recip u=real 1 := by
  have v := Field.mul_inv_cancel (show sqn u≠0 by grind)
  unfold recip
  apply Bridge.ext <;> simp only [mulRe,mulIm,realRe,realIm] <;> unfold sqn at * <;> grind

theorem recipAlg (p : 0 < sqn u) (q : 0 < sqn v') :
    v' = u+(v'-u)*(real 1) ∧
    recip v'=recip u+(v'-u)*((real (-1)*recip u)*recip v') := by
  refine ⟨by apply Bridge.ext <;> simp <;> grind,?_⟩
  have e : ∀ a b c d : C R, a*b=real 1 → c*d=real 1 →
      d=b+(c-a)*(real (-1)*b*d) := by
    intro a b c d l k
    have z : b+(c-a)*(real (-1)*b*d)=b+(a*b)*d-(c*d)*b := by
      apply Bridge.ext <;> simp <;> grind
    rw [z,l,k]
    apply Bridge.ext <;> simp <;> grind
  exact e _ _ _ _ (recipMul p) (recipMul q)

theorem sqPosNear (p : 0 < sqn u) : At u (fun z => 0 < sqn z) :=
  (Smooth0.id (u:=u)).squared.lower p

theorem recipSmooth (p : 0 < sqn u) : Smooth0 recip u := by
  have h := ((Smooth0.id (u:=u)).squared.inv p)
  exact ⟨Cont.real.mul h,Cont.imag.neg.mul h⟩

theorem recipGerm (p : 0 < sqn u) : Germ n recip u := by
  induction n with
  | zero => exact (sqPosNear p).imp (fun _ h => recipSmooth h)
  | succ n ih =>
    exact ⟨_,(sqPosNear p).imp (fun _ h => (recipAlg p h).2),
      (Germ.const (real (-1)*recip u)).mul ih⟩

theorem germEq (h : Germ n f u) (e : At u (fun z => f z=g z)) :
    Germ n g u := by
  cases n with
  | zero =>
    exact (h.cont.and e.open).imp (fun _ v => v.1.localEq v.2)
  | succ n =>
    obtain ⟨d,p,l⟩ := h
    unfold StepAt at p
    refine ⟨_,(p.and e).imp ?_,l⟩
    intro z v
    rw [←v.2,←e.here]
    exact v.1

theorem mulLeft (p : 0 < sqn u) (v : C R) : recip u*(u*v)=v := by
  have e : recip u*(u*v)=(u*recip u)*v := by apply Bridge.ext <;> simp <;> grind
  rw [e,recipMul p]
  apply Bridge.ext <;> simp <;> grind

theorem sqZero (u : C R) (p : ¬0 < sqn u) : u=real 0 := by
  by_cases e : u=real 0
  · exact e
  have h := nonzero_sq e
  have a : u-real 0=u := by apply Bridge.ext <;> simp <;> grind
  rw [a] at h
  exact False.elim (p h)

#print axioms recipGerm

end Witness

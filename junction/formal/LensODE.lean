import LensSeries
import ArborOrient
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Arbor
variable {J H : R → C R}
theorem scale (hc : CompleteUnit R) (p : CP L P Q) (z : C R) :
    CP L (fun t => z*P t) (fun t => z*Q t) := by
  apply ((CP.const hc z).times p hc).change
  intro t _ _;apply Bridge.ext <;>simp <;>grind

theorem reverse (hc : CompleteUnit R) (p : CP L P Q) :
    CP L (fun t => P (L-t)) (fun t => real 0-Q (L-t)) := by
  obtain ⟨a,b,u,v,i⟩ := p
  refine ⟨_,_,primitiveRev u hc,primitiveRev v hc,?_⟩
  intro t l h
  obtain ⟨e,f⟩ := i (L-t) (by grind) (by grind)
  simp only [subRe,subIm,realRe,realIm,e,f,rev]
  grind

structure IV (w : R → R) (L : R) (z : C R) (P Q : R → C R) : Prop where
  position : CP L P Q
  velocity : CP L Q (fun x => z*real (w x)*P x)

theorem IV.reverseFlow (r : IV (rev L w) L z P Q) (hc : CompleteUnit R) :
    IV w L z (fun t => P (L-t)) (fun t => real 0-Q (L-t)) := by
  refine ⟨reverse hc r.position,?_⟩
  apply ((CP.const hc (real 0)).minus (reverse hc r.velocity) hc).change
  intro t _ _
  unfold rev
  rw [show L-(L-t)=t by grind]
  apply Bridge.ext <;>simp <;>grind

theorem IV.scaled (r : IV w L z P Q) (hc : CompleteUnit R) (s : C R) :
    IV w L z (fun t => s*P t) (fun t => s*Q t) := by
  refine ⟨scale hc r.position s,?_⟩
  apply (scale hc r.velocity s).change
  intro t _ _
  apply Bridge.ext <;>simp <;>grind

theorem constantPath (r : CP L P (fun _ => real 0)) (hc : CompleteUnit R) (l : 0≤L) :
    P L=P 0 := by
  obtain ⟨a,b,u,v,i⟩ := r
  have f : ∀ t,0<t → t<L → 0≤a t := fun t k h => by rw [←(i t k h).1];exact le_refl _
  have g : ∀ t,0<t → t<L → 0≤b t := fun t k h => by rw [←(i t k h).2];exact le_refl _
  have := riseOpen hc u (le_refl _) l (le_refl _) f
  have := riseOpen hc v (le_refl _) l (le_refl _) g
  have := riseOpen hc (u.scale hc (-1)) (le_refl _) l (le_refl _) (by
    intro t k h;rw [←(i t k h).1,realRe];grind)
  have := riseOpen hc (v.scale hc (-1)) (le_refl _) l (le_refl _) (by
    intro t k h;rw [←(i t k h).2,realIm];grind)
  apply Bridge.ext <;>grind

theorem IV.wronskian (r : IV w L z P Q) (t : IV w L z J H)
    (hc : CompleteUnit R) (l : 0≤L) :
    P L*H L-Q L*J L=P 0*H 0-Q 0*J 0 := by
  apply constantPath (P:=fun x => P x*H x-Q x*J x) _ hc l
  apply ((r.position.times t.velocity hc).minus (r.velocity.times t.position hc) hc).change
  intro x _ _
  apply Bridge.ext <;>simp <;>grind
#print axioms IV.wronskian
end Optical.Lens

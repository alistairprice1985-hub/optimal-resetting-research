import BackdropMixture
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)

def expandedPiece (S : J2 R) (w ν : R) (Q : C R) :=
  let h := S.first-S.value*(Q*real ν)
  real w*(Q*(S.value*S.second)+real 2*Q*(h*h))

theorem singlePiece (S : J2 R) (w ν : R) (Q : C R) :
    let x := real w*Q
    let y := Q*real ν
    piece S x (x*y) (x*y*y)=expandedPiece S w ν Q := by
  have f (x y : C R) : piece S x (x*y) (x*y*y)=
      x*(S.value*S.second+real 2*((S.first-S.value*y)*(S.first-S.value*y))) := by
    apply Bridge.ext <;> simp [piece] <;> grind
  dsimp only
  rw [f]
  unfold expandedPiece
  generalize S.first-S.value*(Q*real ν)=a
  apply Bridge.ext <;> simp <;> grind

theorem frac (l : 0<mag q) (d : u*q=real 1) (a : C R) : Pole.quot a q=a*u := by
  apply Pole.cancel l
  rw [Pole.times l,show (a*u)*q=a*(u*q) by apply Bridge.ext <;> simp <;> grind,d]
  apply Bridge.ext <;> simp <;> grind

theorem rewritePiece (S : J2 R) (w ν : R) (Q : C R)
    (l : 0<mag q) (d : Q*real ν*q=real 1) (a : C R) (e : a*real ν=real w) :
    let b := Pole.quot a q
    let c := Pole.quot b q
    piece S b c (Pole.quot c q)=expandedPiece S w ν Q := by
  have z : Pole.quot a q=real w*Q := by
    rw [frac l d,←e]; apply Bridge.ext <;> simp <;> grind
  dsimp only
  rw [z,frac l d,frac l d]
  exact singlePiece _ _ _ _

def contribution (x e t ν w : R) := w*(2*(e-x*ν)^2+x*t)

theorem atCenter (h : 0<r) (S : J2 R) (j : S.value=real x) (l : S.first=real e)
    (k : S.second=real t) (a : R) :
    let b := Pole.quot (real a) (real r)
    let c := Pole.quot b (real r)
    piece S b c (Pole.quot c (real r))=real (contribution x e t r⁻¹ (a*r⁻¹)) := by
  have d : real 1*real r⁻¹*real r=real 1 := by
    have := Field.inv_mul_cancel (a:=r) (by grind)
    apply Bridge.ext <;> simp <;> grind
  have p := rewritePiece S (a*r⁻¹) r⁻¹ (real 1) (by rw [magReal (le_of_lt h)]; exact h)
    d (real a) (by apply Bridge.ext <;> simp <;> grind)
  dsimp only at p ⊢
  rw [p]
  apply Bridge.ext <;> simp [expandedPiece,contribution,j,l,k] <;> grind
#print axioms atCenter
end Backdrop
end Prism

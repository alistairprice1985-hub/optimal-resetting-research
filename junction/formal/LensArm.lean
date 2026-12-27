import LensPulse
import OpticCP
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

open Witness Arbor
structure Arm (L : R) (w : R → R) (f : Map R) : Prop where
  regular : ∀ z,0≤z.re → ∀ n, Germ n f z
  normalized : ∀ z,0≤z.re → ∃ P Q, IV w L z P Q ∧ P 0=real 1 ∧ Q L=real 0 ∧ f z=real 0-Q 0

theorem arm (hc : CompleteUnit R) (d : Density L w) (l : 0≤L) :
    ∃ f, Arm L w f := by
  obtain ⟨X,Y,p⟩ := pulse hc (revDensity d) l
  have y (z : C R) (j : 0≤z.re) : 0<sqn (X z) := by
    obtain ⟨P,Q,h,r,q,i,_⟩ := p.flow z
    rw [←i]
    exact h.norm hc (fun x i => le_trans zero_le_one ((revDensity d).floor x i)) j q r l
  refine ⟨fun z => recip (X z)*Y z,?_,?_⟩
  · intro z j n
    exact ((recipGerm (y z j)).comp (p.regular n z).1).mul (p.regular n z).2
  intro z j
  obtain ⟨P,Q,h,r,q,i,b⟩ := p.flow z
  refine ⟨_,_,(h.reverseFlow hc).scaled hc (recip (X z)),?_,?_,?_⟩
  · rw [show L-0=L by grind,i,show recip (X z)*X z=X z*recip (X z) by
      apply Bridge.ext <;>simp <;>grind,recipMul (y z j)]
  · rw [show L-L=0 by grind,q];apply Bridge.ext <;>simp <;>grind
  rw [show L-0=L by grind,b]
  apply Bridge.ext <;>simp <;>grind

variable {H : Map R}
theorem Arm.value (a : Arm L w H) (hc : CompleteUnit R) (l : 0≤L)
    (j : 0≤z.re) (r : IV w L z P Q) (p : P 0=real 1) (q : Q L=real 0) :
    H z=real 0-Q 0 := by
  obtain ⟨F,G,i,u,v,e⟩ := a.normalized z j
  have y := i.wronskian r hc l
  rw [u,v,p,q] at y
  rw [e]
  have := congrArg (fun z => z.re) y
  have := congrArg (fun z => z.im) y
  apply Bridge.ext <;> simp at * <;> grind

theorem Arm.physical (a : Arm L w H) (hc : CompleteUnit R) (l : 0≤L) (j : 0≤r)
    (e : Short.RI.Edge w L r 0 f g) (p : f 0=1) (q : g L=0) : H (real r)=real (-g 0) := by
  have i := homogeneousEdge e
  have y : IV w L (real r) (fun x => real (f x)) (fun x => real (g x)) := by
    refine ⟨CP.scalar hc i.value,?_⟩
    apply (CP.scalar hc i.deriv).change
    intro t _ _;apply Bridge.ext <;>simp <;>grind
  rw [a.value hc l (z:=real r) j y (by rw [p]) (by rw [q])]
  apply Bridge.ext <;>simp <;>grind

theorem Arm.scaled (a : Arm L w H) (k : 0<B) (i : 0≤(z*z-real 1).re) :
    ∃ P Q, Ode z B w L P Q ∧ P 0=real 1 ∧ Q L=real 0 ∧
      H (real B⁻¹*(z*z-real 1))=real 0-Q 0 := by
  have j : 0≤(real B⁻¹*(z*z-real 1)).re := by
    rw [mulRe,realRe,realIm]
    have := mul_nonneg (le_of_lt (inv_pos_iff.mpr k)) i;grind
  obtain ⟨P,Q,r,p,q,e⟩ := a.normalized _ j
  refine ⟨P,Q,⟨r.position,r.velocity.change ?_⟩,p,q,e⟩
  intro t _ _;apply Bridge.ext <;>simp <;>grind

theorem neumann (hc : CompleteUnit R) (l : 0≤L) (d : Density L w) (k : 0<B)
    (i : 0≤(z*z-real 1).re) :
    ∃ P Q, Ode z B w L P Q ∧ P 0=real 1 ∧ Q L=real 0 := by
  obtain ⟨_,a⟩ := arm hc d l
  obtain ⟨P,Q,r,p,q,_⟩ := a.scaled k i
  exact ⟨P,Q,r,p,q⟩
#print axioms neumann
#print axioms Arm.physical
end Optical.Lens

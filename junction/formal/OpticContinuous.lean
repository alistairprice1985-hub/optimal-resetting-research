import OpticRealValue
import OpticInterval
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Brouwer
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
variable {F : (Nat → R) → Stage R} {m : Nat}
variable {a b : (Nat → R) → R} {f g : (Nat → R) → C R}
open Short.RI Short.Vol
variable {E : R → R} {K : R} {Y' : (Nat → R) → R}
theorem installedContinuous (hc : CompleteUnit R)
    (h : ∀ i,Scalar n A (fun Z => P Z i))
    (places : ∀ Z,A Z → ∃ js,∃ o : Installed (P Z) m d y t k B X K js,
      ∃ sol : Solver o.arm, Y' Z=r*sol.model.rho r)
    (hr : 0≤r) (e : Switch.BM.Exponential E) (m0 : y=E (-2*s))
    (sp : 0≤s) (l : 1≤x) (eq : r*B=x^2-1) (ty : t*y=1) :
    Scalar n A Y' := by
  have p (Z) (v : A Z) : Plan (P Z) m d y := by
    obtain ⟨_,o,_⟩ := places Z v
    exact o.plan
  have i : 0≤y := by rw [m0];exact le_of_lt (e.pos _)
  have j : y≤1 := by rw [m0];exact le_trans (e.mono (y:=0) (by grind)) (by rw [e.zero];exact le_refl _)
  have w : Scalar n A (fun Z => coreWidth (P Z) m d y t k) :=
    (Bank.seed h p).span i j ty ((Bank.seed h p).firstScalar i j (h 0) d) (fun Z v => (p Z v).start) k
  have ex : ∃ μ : R,0≤μ ∧ μ^2=1024*(x^2-1) := by
    by_cases a : 0<1024*(x^2-1)
    · obtain ⟨μ,z,t⟩ := positiveRoot hc a
      exact ⟨μ,le_of_lt z,t⟩
    have := mul_nonneg (show 0≤x-1 by grind) (show 0≤x+1 by grind)
    exact ⟨0,le_refl _,by grind⟩
  obtain ⟨μ,a,b⟩ := ex
  let H := fun Z => terminalValue E μ (X-coreWidth (P Z) m d y t k)
  let W := real (E (-2*s*x))
  have matchEq (Z) (v : A Z) :
      0≤H Z ∧ real (Y' Z)=response (P Z) m d y k (real x) W (real (H Z)) := by
    obtain ⟨_,o,sol,q⟩ := places Z v
    rw [q]
    exact o.responseEq sol hr e m0 sp l eq a b
  have v := Cart.scalar (terminalScalar e ((Scalar.const X).sub w) μ)
  have xp : 0<(real x).re := by rw [realRe];grind
  have l0 : mag W≤1 := by
    unfold W;rw [magReal (le_of_lt (e.pos _))]
    have := mul_nonneg sp (show 0≤x by grind)
    exact le_trans (e.mono (y:=0) (by grind)) (by rw [e.zero];exact le_refl _)
  have r0 (Z) (v : A Z) : 0≤dot (real x) (real (H Z)) := by
    have := mul_nonneg (show 0≤x by grind) (matchEq Z v).1
    unfold dot;simp only [realRe,realIm];grind
  have z := (responseCart h p i j l0 xp v r0 k).re
  intro Z u ε ep
  obtain ⟨δ,i,j⟩ := z Z u ε ep
  refine ⟨δ,i,?_⟩
  intro Y g n0
  have h1 := j Y g n0
  change -ε≤(real (Y' Z)).re-(real (Y' Y)).re ∧ (real (Y' Z)).re-(real (Y' Y)).re≤ε
  rw [(matchEq Z u).2,(matchEq Y g).2]
  exact h1
#print axioms installedContinuous
end Optical

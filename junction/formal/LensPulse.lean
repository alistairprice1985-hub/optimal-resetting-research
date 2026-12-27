import LensEnergy
import LensIntegrate
import LensCos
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

structure Pulse (L : R) (w : R → R) (X Y : Map R) : Prop where
  regular : ∀ n z, Germ n X z ∧ Germ n Y z
  flow : ∀ z,∃ P Q, IV w L z P Q ∧ P 0=real 1 ∧ Q 0=real 0 ∧ P L=X z ∧ Q L=Y z

theorem pulse (hc : CompleteUnit R) (d : Density L w) (l : 0≤L) :
    ∃ X Y, Pulse L w X Y := by
  obtain ⟨_,_,p⟩ := regPair hc l d
  let t := cosTable hc d l p.cos
  have o : Nonneg L w := fun x i => le_trans zero_le_one (d.floor x i)
  let s := t.weighted d.variation o
  let j := s.integrated hc l
  let i : Inside L L := ⟨l,le_refl _⟩
  refine ⟨evaluate hc t L,fun z => z*evaluate hc j L z,fun n z =>
    ⟨evaluateGerm hc t i z n,Germ.id.mul (evaluateGerm hc j i z n)⟩,?_⟩
  intro z
  let P := fun x => evaluate hc t x z
  let Q := fun x => z*evaluate hc j x z
  have a (x : R) (i : Inside L x) : P x=real 1+z*evaluate hc (j.integrated hc l) x z :=
    recur hc d l t o i z
  refine ⟨P,Q,⟨?_,?_⟩,?_,?_,rfl,rfl⟩
  · have u := (CP.const hc (real 1)).plus (scale hc (intCP hc j l z) z) hc
    apply Optical.Lens.replace (u.change (g:=Q) ?_) a
    intro x _ _;unfold Q;apply Bridge.ext <;>simp <;>grind
  · apply (scale hc (intCP hc s l z) z).change
    intro x h u
    unfold s P
    rw [evalWeight hc t d.variation o ⟨le_of_lt h,le_of_lt u⟩]
    apply Bridge.ext <;>simp <;>grind
  · rw [a 0 ⟨le_refl _,l⟩,evalZero hc j l z]
    apply Bridge.ext <;>simp <;>grind
  unfold Q j
  rw [evalZero hc s l z]
  apply Bridge.ext <;>simp <;>grind
#print axioms pulse
end Optical.Lens

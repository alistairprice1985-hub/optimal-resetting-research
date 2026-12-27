import LensTable
import RegBasis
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

variable {hc : CompleteUnit R} {d₀ : Density L w} {C₀ : R → R → R}
theorem intMonotone (c : CompleteUnit R) (r : Reg L f) (h : Nonneg L f)
    (i : Inside L x) : I f x ≤ I f L :=
  rise c (Pr.primitive r c) i.1 i.2 (le_refl _) (fun _ a b => h _ ⟨le_trans i.1 a,b⟩)

theorem cosTable (c : CompleteUnit R) (d : Density L w) (l : 0≤L)
    (s : Solves (kernel c d).op (mono 0) C₀) :
    Table L (coeff (kernel c d).op (mono 0)) := by
  have k := fun n => admissible s.init n
  have y := fun n => Short.Vol.nn s.init s.positive n
  refine ⟨k,fun x i n => y n x i,_,s.entire ⟨l,le_refl _⟩,?_⟩
  intro x i n
  cases n with
  | zero => unfold coeff;rw [iter];unfold mono;rw [Semiring.pow_zero,Semiring.pow_zero];exact le_refl _
  | succ n =>
    have a := d.variation.mul (f:=w) (g:=iter (kernel c d).op (mono 0) n) (k n)
    have b : Nonneg L (I (wt w (iter (kernel c d).op (mono 0) n))) := by
      apply (regOp c L).nn (f:=wt w (iter (kernel c d).op (mono 0) n)) a
      intro t u
      exact mul_nonneg (le_trans zero_le_one (d.floor t u)) (y n t u)
    exact intMonotone c (ofBV (a.map c)) b i

theorem recur (c : CompleteUnit R) (d : Density L w) (l : 0≤L)
    (t : Table L (coeff (kernel c d).op (mono 0))) (o : Nonneg L w)
    (i : Inside L x) (z : C R) :
    evaluate c t x z=real 1+z*evaluate c
      (((t.weighted d.variation o).integrated c l).integrated c l) x z := by
  have y := (evalSum c t i z).tail
  have k := (evalSum c (((t.weighted d.variation o).integrated c l).integrated c l) i z).left z
  have a : evaluate c t x z-real 1=z*evaluate c
      (((t.weighted d.variation o).integrated c l).integrated c l) x z := by
    have f : real (coeff (kernel c d).op (mono 0) x 0)*pow z 0=real 1 := by
      unfold coeff;rw [iter,pow];unfold mono;rw [Semiring.pow_zero]
      apply Bridge.ext <;>simp <;>grind
    rw [f] at y
    apply y.unique
    apply k.eq
    intro j
    rw [show coeff (kernel c d).op (mono 0) x (j+1)=
      integ (integ (weight w (coeff (kernel c d).op (mono 0)))) x j from rfl,pow]
    apply Bridge.ext <;>simp <;>grind
  rw [←a];apply Bridge.ext <;>simp <;>grind
#print axioms recur
end Optical.Lens

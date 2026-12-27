import LatticePath
import LatticeSample
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

open Short.RI Short.Vol Correct.Barrier
variable {F G : R → C R} {A₁ A₂ σ G₀ : R → R}

theorem pathSample (hc : CompleteUnit R) (o : 0<h) (i : 0<d) (l : 1≤L) (j : d*L≤B)
    (u : 0≤z.re) (v : mag z≤L) (r : 0≤τ) (p : CP τ F (fun t => real (2*σ t)*z*F t))
    (q : Pr τ G₀ σ) (m : ∀ t,0<t → t<τ → 0≤σ t) (e : G₀ 0=0) (f : G₀ τ=h*d)
    (y : F τ=real 1) : Sample h B (real d*z) (F 0) := by
  have k := mul_pos o i
  have a := mul_pos k (show 0<L by grind)
  have b := mul_le_mul_of_nonneg_left j (le_of_lt o)
  have unit (s : R) (t : 0≤s) (w : s≤τ) := pathUnit p hc t w (by
    intro x l h
    rw [mulRe,realRe,realIm]
    have := mul_nonneg (m x l h) (show 0≤z.re by grind)
    grind) y
  have scale (x : R) (l : 0<x) (h : x<τ) : mag (real (2*σ x)*z)≤2*σ x*L := by
    have := m x l h
    exact cprod (by rw [magReal (by grind)];exact le_refl _) v
  have one (s : R) (t : 0≤s) (w : s≤τ) : mag (real 1-F s)≤4*L*(h*d) := by
    have g := pathBound p q hc t w m e (show 0≤2*L by grind) (by
      intro x l n
      exact le_trans (cprod (scale x l n) (unit x (le_of_lt l) (le_of_lt n))) (by grind))
    rw [y,f] at g
    grind
  refine ⟨le_trans (cprod (by rw [magReal (le_of_lt i)];exact le_refl _) v) j,
    unit 0 (le_refl _) r,le_trans (one 0 (le_refl _) r) (by grind),?_⟩
  have z₀ := p.minus ((CP.scalar hc (q.scale hc 2)).times (CP.const hc z) hc) hc
  have w := pathBound z₀ q hc (le_refl _) r m e
    (show 0≤8*L^2*(h*d) by have := mul_nonneg (sq_nonneg (a:=L)) (le_of_lt k);grind) (by
      intro x i j
      rw [show ∀ A B:C R,A*z*B-(A*z+real (2*G₀ x)*real 0)=real 0-(A*z*(real 1-B)) by
        intros;apply Bridge.ext <;> simp <;> grind,Pole.magNeg]
      exact le_trans (cprod (scale x i j) (one x (le_of_lt i) (le_of_lt j))) (by grind))
  rw [f,y,e,show real 1-real (2*(h*d))*z-(F 0-real (2*0)*z)=
      real 1-F 0-real (2*h)*(real d*z) by apply Bridge.ext <;>simp <;>grind] at w
  have := mul_nonneg (show 0≤h*B-h*d*L by grind) (show 0≤h*B+h*d*L by grind)
  exact le_trans w (by grind)

variable {Z : C R}
theorem diskSamples (p : Sample h B P W) (q : Sample h B Q Z) : Samples h B 1 P Q W Z := by
  refine ⟨p,q,le_trans (magSub _ _) (by have := p.cap;have := q.cap;grind),?_,?_⟩
  · rw [show W-Z=real 1-Z-(real 1-W) by apply Bridge.ext <;>simp <;>grind]
    exact le_trans (magSub _ _) (by have := p.first;have := q.first;grind)
  exact le_trans (magSub _ _) (by have := p.second;have := q.second;grind)
#print axioms pathSample
end Optical.Lattice

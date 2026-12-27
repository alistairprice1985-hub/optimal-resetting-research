import LensODE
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

theorem IV.energy (r : IV w L z P Q) (hc : CompleteUnit R) (v : Nonneg L w)
    (j : 0≤z.re) (q : Q 0=real 0) (i : Inside L x) :
    0≤(P x).re*(Q x).re+(P x).im*(Q x).im := by
  obtain ⟨a,b,f,g,y⟩ := r.position
  obtain ⟨c,d,u,t,k⟩ := r.velocity
  have m := riseOpen hc ((f.product u hc).plus (g.product t hc) hc)
    (le_refl _) i.1 i.2 (by
      intro s l h
      have e := lt_of_lt_of_le h i.2
      obtain ⟨j₁,j₂⟩ := y s l e
      obtain ⟨u₁,u₂⟩ := k s l e
      have := mul_nonneg (mul_nonneg j (v s ⟨le_of_lt l,le_of_lt e⟩))
        (show 0≤(P s).re^2+(P s).im^2 by rw [←magSq];exact sq_nonneg)
      have := sq_nonneg (a:=(Q s).re)
      have := sq_nonneg (a:=(Q s).im)
      unfold flux
      rw [←j₁,←j₂,←u₁,←u₂]
      simp only [mulRe,mulIm,realRe,realIm]
      grind)
  rw [q,realRe,realIm] at m
  grind

theorem IV.norm (r : IV w L z P Q) (hc : CompleteUnit R) (v : Nonneg L w)
    (j : 0≤z.re) (q : Q 0=real 0) (p : P 0=real 1) (l : 0≤L) :
    0<sqn (P L) := by
  obtain ⟨a,b,f,g,y⟩ := r.position
  have m := riseOpen hc ((f.product f hc).plus (g.product g hc) hc)
    (le_refl _) l (le_refl _) (by
      intro s h e
      obtain ⟨j₁,j₂⟩ := y s h e
      have := r.energy hc v j q ⟨le_of_lt h,le_of_lt e⟩
      unfold flux
      rw [←j₁,←j₂];grind)
  rw [p,realRe,realIm] at m
  unfold sqn;grind

theorem replace (p : CP L P Q)
    (h : ∀ x,Inside L x → Y₀ x=P x) : CP L Y₀ Q := by
  obtain ⟨a,b,u,v,i⟩ := p
  exact ⟨_,_,u.change (fun x e => by rw [h x e]),v.change (fun x e => by rw [h x e]),i⟩
#print axioms IV.norm
end Optical.Lens

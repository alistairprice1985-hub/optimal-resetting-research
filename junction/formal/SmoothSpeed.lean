import LensArm
import TaperSetup
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Correct.Barrier
open Lens
variable {w₀ w₁ : R → R} {P Q J T : R → Bridge.C R} {Z : Bridge.C R}
variable {U V : Map R} {ε : R}

theorem terminalEnergy (r : IV w₀ L Z P Q) (hc : CompleteUnit R) (v : Nonneg L w₀)
    (j : 0≤Z.re) (q : Q L=real 0) (i : Inside L x) :
    (P x).re*(Q x).re+(P x).im*(Q x).im≤0 := by
  obtain ⟨a,b,f,g,y⟩ := r.position
  obtain ⟨c,d,u,t,k⟩ := r.velocity
  have m := riseOpen hc ((f.product u hc).plus (g.product t hc) hc)
    i.1 i.2 (le_refl _) (by
      intro s l h
      have e := lt_of_le_of_lt i.1 l
      obtain ⟨j₁,j₂⟩ := y s e h
      obtain ⟨u₁,u₂⟩ := k s e h
      have := mul_nonneg (mul_nonneg j (v s ⟨le_of_lt e,le_of_lt h⟩))
        (show 0≤(P s).re^2+(P s).im^2 by rw [←magSq];exact sq_nonneg)
      have := sq_nonneg (a:=(Q s).re)
      have := sq_nonneg (a:=(Q s).im)
      unfold flux
      rw [←j₁,←j₂,←u₁,←u₂]
      simp only [mulRe,mulIm,realRe,realIm]
      grind)
  rw [q,realRe,realIm] at m
  grind

theorem relaxed (r : IV w₀ L Z P Q) (hc : CompleteUnit R) (v : Nonneg L w₀)
    (j : 0≤Z.re) (q : Q L=real 0) (p : P 0=real 1) (i : Inside L x) : mag (P x)≤1 := by
  obtain ⟨a,b,f,g,y⟩ := r.position
  have m := riseOpen hc (((f.product f hc).plus (g.product g hc) hc).scale hc (-1))
    (le_refl _) i.1 i.2 (by
      intro s h e
      have l:=lt_of_lt_of_le e i.2
      obtain ⟨j₁,j₂⟩ := y s h l
      have := terminalEnergy r hc v j q ⟨le_of_lt h,le_of_lt l⟩
      unfold flux
      rw [←j₁,←j₂];grind)
  rw [p,realRe,realIm] at m
  have :=magSq (P x)
  have :=sq_nonneg (a:=mag (P x)-1)
  grind

theorem incAbs (p : Pr L f g) (hc : CompleteUnit R) (v : Inside L x)
    (h : ∀ t,0<t → t<L → -K≤g t ∧ g t≤K) (k : 0≤K) :
    -(K*L)≤f L-f x ∧ f L-f x≤K*L := by
  have d := (Pr.ident (L:=L) hc).scale hc K
  have i := riseOpen hc (d.minus p hc) v.1 v.2 (le_refl _) (by
    intro t l e;have :=(h t (lt_of_le_of_lt v.1 l) e).2;grind)
  have j := riseOpen hc (d.plus p hc) v.1 v.2 (le_refl _) (by
    intro t l e;have :=(h t (lt_of_le_of_lt v.1 l) e).1;grind)
  have :=mul_nonneg k v.1
  grind

#print axioms relaxed

end Optical.Taper

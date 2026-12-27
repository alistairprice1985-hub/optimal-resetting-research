import WitnessCauchy
import WitnessJets
import WitnessLarge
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

variable {m : Table R} {T : Nat → Map R} {f : Map R}

theorem matchInterval (hc : CompleteUnit R) (hs : 0<s) (hD : s<D) (d : Moments.Ladder m (N+1))
    (v : ∀ x, 0<x → x<D → (T 0 (real x)).re=m 0 x)
    (e : ∀ i, i<N → StepAt (T i) (T (i+1)) (real s))
    (g : ∀ i, i≤N → Germ 3 (T i) (real s)) :
    ∀ i, i≤N → line T i s 0=m i s := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have z : ∀ j, j<i → line T (0+j) s 0=m j s := by
      intro j hj
      rw [Nat.zero_add]
      exact ih j hj (by omega)
    have t := linePoly e (j:=0) (n:=i) (a:=fun j => m j s) (by omega) z
    have q := (lineCont (g i hi)).sub (Cont.const (m i s))
    have u : line T i s 0-m i s=0 := by
      apply flatCoeff q (polyApprox hc hs d hi)
      apply (t.and ((Cont.real.lower hs).and (Cont.real.upper hD))).imp
      intro x y l
      have a : line T 0 x 0=m 0 x := by
        unfold line
        rw [Semiring.pow_zero,Semiring.one_mul]
        exact v _ l.2.1 l.2.2
      have b := l.1
      rw [a,Nat.zero_add] at b
      exact b
    grind

theorem intervalCoefficients (hc : CompleteUnit R) (hs : 0<s) (hD : s<D)
    (d : Moments.Ladder m (N+1)) (v : ∀ x, 0<x → x<D → (f (real x)).re=m 0 x)
    (c : Germ (N+3) f (real s)) :
    Coefficients f s N (scaled s 1 m) := by
  obtain ⟨T,rfl,e,w⟩ := c.tails
  have a : ∀ i, i≤N → Germ 3 (T i) (real s) := by
    intro i hi
    exact ⟨_,e i (by omega),_,e (i+1) (by omega),_,e (i+2) (by omega),w (i+3) (by omega)⟩
  have l : ∀ i, i<N → StepAt (T i) (T (i+1)) (real s) := fun i hi => e i (by omega)
  refine ⟨T,rfl,l,a,?_⟩
  intro i hi
  have p := matchInterval hc hs hD d v l a i hi
  unfold scaled
  rw [←p,show (-4*s)=4*s*(-1) by grind,Moments.pow_mul_base (4*s) (-1) i]
  unfold line real
  grind


variable [Euclidean R]
theorem cauchyBox {δ : R} (hc : CompleteUnit R) (hp : 0<δ)
    (d : Moments.Ladder m (N+1)) (v : ∀ x,0<x → x<48*δ → (f (real x)).re=m 0 x)
    (g : ∀ z,mag z≤48*δ → ∀ j,Germ j f z) (h : ∀ z,mag z≤48*δ → mag (f z)≤B)
    (hs : 0<s) (small : s≤9*δ) :
    Abs (m N s) (B*((18*δ)⁻¹)^N) := by
  have w (z : C R) (l : sqn (z-real s) ≤ (36*δ)^2) : mag z ≤ 48*δ := by
    have j := magAdd (z-real s) (real s)
    rw [magReal (by grind),show z-real s+real s=z by apply Bridge.ext <;> simp <;> grind] at j
    have r := sq_le (show 0 ≤ 36*δ by grind) (a:=mag (z-real s))
      (by rw [magSq]; exact l)
    grind
  have c := intervalCoefficients hc hs (by grind : s<48*δ) d v
    (g (real s) (by rw [magReal (by grind)]; grind) _)
  have b := inv_pos_iff.mpr (show 0<18*δ by grind)
  have e : 36*δ*(18*δ)⁻¹=2 := by
    have := Field.mul_inv_cancel (show 18*δ≠0 by grind)
    grind
  obtain ⟨z,x,y⟩ := c.approx hc (show 0<36*δ by grind) (fun _ l => g _ (w _ l) 3)
    (fun _ l => h _ (w _ l)) b e N (le_refl _)
  have a := (oddScale (le_of_lt hs) N).mul ((magRe z).up y)
  unfold scaled at x
  exact (a.rewrite (show (-4*s)^N*z.re=(4*s)^N*m N s by grind) rfl).drop
    (Moments.power_pos (by grind) N)

#print axioms cauchyBox

end Witness


import BandGrid
import VolVariation
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}
theorem tiny {a b C : R} (pos : 0 < C) (h : ∀ d : R, 0 < d → a-b ≤ d*C) : a ≤ b := by
  by_cases u : b < a
  · have q := h ((a-b)*(C+C)⁻¹) (mul_pos (show 0 < a-b by grind)
      (inv_pos_iff.mpr (by grind)))
    have t := Field.inv_mul_cancel (a:=C+C) (by grind)
    have := congrArg (fun x => (a-b)*x) t
    dsimp only at this
    grind
  grind

namespace Space
variable (p : Space l X) {n : Nat} {K M : R}

theorem zero (l : Law T R (fun _ => True)) (X : T → R) (d : R) (f g : T → R) :
    pair l f (applyK l X (grid d 0) g)=0 := by
  have e : applyK l X (grid d 0) g=(fun _ => 0) := by
    funext t
    unfold applyK
    simp only [grid,show ∀ x : R, 0*x=0 by intro; grind,l.value]
  rw [e]
  simp only [pair,show ∀ x : R, x*0=0 by intro; grind,l.value]

include p

theorem symm (u : l.ok f) (v : l.ok g) (d : R) (n : Nat) :
    pair l f (applyK l X (grid d n) g)=pair l g (applyK l X (grid d n) f) := by
  induction n with
  | zero => rw [zero,zero]
  | succ n ih =>
    rw [p.step d n u v,p.step d n v u,ih]
    grind

theorem pos (u : l.ok f) (hd : 0 ≤ d) (n : Nat) :
    0 ≤ pair l f (applyK l X (grid d n) f) := by
  induction n with
  | zero => rw [zero]; exact le_refl _
  | succ n ih =>
    rw [p.step d n u u]
    have := mul_nonneg hd (sq_nonneg (a:=pair l (fun i => ind (((n+1:Nat):R)*d) (X i)) f))
    grind

theorem err (u : l.ok f) (v : l.ok g)
    (kf : ∀ t, -K ≤ f t ∧ f t ≤ K) (kg : ∀ t, -M ≤ g t ∧ g t ≤ M)
    (hd : 0 ≤ d) (h : 1 ≤ (n:R)*d) :
    -(K*(d*M)) ≤ pair l f (applyK l X low g)-pair l f (applyK l X (grid d n) g) ∧
    pair l f (applyK l X low g)-pair l f (applyK l X (grid d n) g) ≤ K*(d*M) := by
  apply l.difference (l.mul _ _ u (p.map d n v)) (l.mul _ _ u (p.image v))
  intro t _
  have e := l.difference (l.mul _ _ (p.row d (X t) n) v)
    (l.mul _ _ (p.kernel (X t)) v) (a:=d*M) (by
      intro s _
      have j := approx hd (p.unit t).1 (p.unit s).1 n (le_trans
        (le_trans (low_spec (p.unit t).1 (p.unit s).1 (p.unit s).1 (p.unit s).2).leRight
          (le_refl _)) h)
      have := Short.Vol.sand j (kg s)
      grind)
  have := Short.Vol.sand (kf t) e
  unfold applyK
  grind

theorem le (hc : CompleteUnit R) (u : l.ok f) (v : l.ok g) :
    pair l f (applyK l X low g) ≤ pair l g (applyK l X low f) := by
  obtain ⟨K,k,a⟩ := p.bound _ u
  obtain ⟨M,m,b⟩ := p.bound _ v
  apply tiny (mul_pos (show (0:R)<2 by grind) (mul_pos k m))
  intro d hd
  obtain ⟨n,q,_⟩ := DiskProof.stepCount hc hd zero_lt_one
  have i := p.err u v a b (le_of_lt hd) (le_of_lt q)
  have j := p.err v u b a (le_of_lt hd) (le_of_lt q)
  rw [p.symm u v d n] at i
  grind

theorem semipositive (hc : CompleteUnit R) (u : l.ok f) :
    0 ≤ pair l f (applyK l X low f) := by
  obtain ⟨K,k,a⟩ := p.bound _ u
  apply tiny (mul_pos k k)
  intro d hd
  obtain ⟨n,q,_⟩ := DiskProof.stepCount hc hd zero_lt_one
  have := p.err u u a a (le_of_lt hd) (le_of_lt q)
  have := p.pos u (le_of_lt hd) n
  grind

#print axioms semipositive
#print axioms le
end Space
end Band

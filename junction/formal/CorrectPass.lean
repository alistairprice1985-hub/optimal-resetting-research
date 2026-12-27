import CorrectFrame
import CorrectNormalize
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f : Nat → Frame R} {A B v : R}

theorem shrinking (hc : CompleteUnit R)
    (e : Lim (fun i => (f i).e) 0)
    (a : Lim (fun i => (f i).curvature) A)
    (b : Lim (fun i => (f i).B) B) (p : Lim (fun i => (f i).v) v) :
    Lim (fun i => (f i).u) 0 := by
  intro δ t
  have j := (((Lim.const 2112).mul a).mul e).mul
    ((((Lim.const (δ^4)).mul (p.mul b)).add (a.mul e)).cube)
  have d := pos4 t
  have k := j.up (show 2112*A*0*(δ^4*(v*B)+A*0)^3 < (δ^4)^3 by
    have := mul_pos d (mul_pos d d); grind)
  apply k.imp
  intro i h
  have u := (f i).up
  have l : (f i).u < δ := by
    by_cases x : δ ≤ (f i).u
    · exact False.elim ((not_lt_of_ge ((f i).coercive hc t x)) h)
    grind
  unfold DiskProof.Close
  grind

namespace Lim
variable {α β γ ζ ω V H D g z u L e : R}
variable {a b c d f₁ U E M : Nat → R}

theorem peakLim (h : Lim a H) (k : Lim b D) (j : Lim c g) (p : Lim d z) (q : Lim f₁ v) :
    Lim (fun i => peak (a i) (b i) (c i) (d i) (f₁ i)) (peak H D g z v) :=
  ((h.sub (k.mul q)).mul p).sub (j.mul p.sq)

theorem rightLim (h : Lim a H) (k : Lim b D) (j : Lim c g) (p : Lim d z) (q : Lim f₁ v)
    (m : Lim M B) {W : Nat → R} (w : Lim W L) (l : Lim E 0) (x : R) :
    Lim (fun i => right (a i) (b i) (c i) (d i) (f₁ i) (M i) (W i) (E i) x)
      (v*(x^2*peak H D g z v+B)) := by
  have t := q.mul (((const (x^2)).mul (((h.peakLim k j p q).add
    ((w.mul l.sq).mul (const ((x^2)^2)))).add (((k.mul q).mul l).mul (const (x^2))))).add m)
  exact t.congr (fun _ => rfl) (by grind)

theorem leftLim (l : Lim U 0) (x : R) :
    Lim (fun i => left x (U i)) x := by
  have a := l.mul (const x)
  have h := ((const x).mul ((const 1).sub a)).mul ((const 1).sub ((const 2).mul a.sq))
  exact h.congr (fun _ => rfl) (by grind)

theorem costLim (h : Lim a H) (k : Lim b D) (j : Lim c g) (p : Lim d z) (q : Lim f₁ v)
    (m : Lim M B) (l : Lim E 0) (u : Lim U 0) (τ : R) :
    Lim (fun i => cost (a i) (b i) (c i) (d i) (f₁ i) (M i) (E i) (U i) τ)
      (3*v*B*(z*v*peak H D g z v)) := by
  have r := (h.peakLim k j p q).add (((const 2).mul m).mul u.sq)
  have v₁ := q.mul m
  have t := ((const 3).mul v₁).mul (((p.mul q).mul r).add ((l.mul (const τ⁻¹)).mul v₁))
  exact t.congr (fun _ => rfl) (by grind)
#print axioms costLim
end Lim
#print axioms shrinking
end Correct

import OpticStage
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
namespace Stage
variable {f : Stage R}
namespace Good
theorem tiny (p : f.Good n) : norm f.coeff<1 := by
  have := p.small;have := p.fee;grind

theorem dSize (p : f.Good n) (t : mag z≤1) : 1≤mag (f.D n z) := by
  have a : 0≤f.d := by have := p.floor;grind
  have l := floorAdd (real f.d) (z*valP f.Q (n+1) z)
  rw [magReal a] at l
  have m := cprod t (size f.Q (n+1) t)
  have y := p.gap
  have := costNN f.P (n+1)
  have := costNN f.Q (n+1)
  unfold budget at y
  unfold D
  grind

theorem dPos (p : f.Good n) (t : mag z≤1) : 0<mag (f.D n z) := lt_of_lt_of_le zero_lt_one (p.dSize t)
theorem eq (p : f.Good n) (t : mag z≤1) : f.reflect n z*f.D n z=f.A n z :=
  Pole.times (p.dPos t) _
theorem smallR (p : f.Good n) (t : mag z≤1) : mag (f.reflect n z)≤f.budget n := by
  have v := mul_le_mul_of_nonneg_left (p.dSize t) (magNN (f.reflect n z))
  rw [←magMul,p.eq t] at v
  have := size f.P (n+1) t
  have := costNN f.Q (n+1)
  unfold A at v
  unfold budget
  grind

theorem numStep (p : f.Good n) (z : C R) :
    z*f.next.A n z=f.A n z-real f.coeff*f.D n z := by
  change z*valP (combine (drop f.P) f.Q f.coeff) (n+1) z=_
  rw [valCombine,(extensionP p.num.dropUp z).2,D,show f.A n z=real (f.P 0)+z*valP (drop f.P) n z by rfl,←p.divide]
  apply Bridge.ext <;> simp <;> grind
theorem denStep (p : f.Good n) (z : C R) :
    f.next.D n z=f.D n z-real f.coeff*f.A n z := by
  change real (f.d-f.coeff*f.P 0)+z*valP (combine f.Q (drop f.P) f.coeff) (n+1) z=_
  rw [valCombine,(extensionP p.num.dropUp z).2,D,show f.A n z=real (f.P 0)+z*valP (drop f.P) n z by rfl]
  apply Bridge.ext <;> simp <;> grind
end Good
end Stage
#print axioms Stage.Good.numStep
end Optical

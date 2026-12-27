import OpticForward
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def wave (b r : R) := b*((1+r)^2)⁻¹
theorem waveInit (sb : 65≤100*b) (tb : 100*b≤210) (ss : 0≤s) (ts : 512*s≤1)
    (i : -1≤512*r) (j : 512*r≤1) : Forward (wave b r) s := by
  have h : 0<1+r := by grind
  have l := square h
  have eq : wave b r*(1+r)^2=b := by
    rw [wave,Semiring.mul_assoc,Field.inv_mul_cancel (by intro hh;rw [hh] at l;grind),Semiring.mul_one]
  have m := mul_nonneg (show 0≤1-100*r by grind) (show 0≤1+100*r by grind)
  have d : 98≤100*(1+r)^2 ∧ 100*(1+r)^2≤103 := by have := sq_nonneg (a:=r);grind
  have e : 62≤100*wave b r := by
    apply (mul_le_mul_iff_of_pos_right l).mp
    rw [Semiring.mul_assoc,eq];grind
  have f : 100*wave b r≤250 := by
    apply (mul_le_mul_iff_of_pos_right l).mp
    rw [Semiring.mul_assoc,eq];grind
  have u := mul_le_mul_of_nonneg_right e (show 0≤1-2*s by grind)
  exact ⟨ts,ss,by grind,by grind,by grind⟩

theorem Forward.area (p : Forward a s) (i : -1≤512*x) (j : 512*x≤1)
    (m : -1≤512*y) (n : 512*y≤1) : 1≤2*a*(1+x)*(1+y) ∧ a*(1+x)*(1+y)≤4 := by
  have u := p.bounds
  have e := mul_le_mul_of_nonneg_left (show 99≤100*(1+x) by grind) (le_of_lt p.pos)
  have f := mul_le_mul_of_nonneg_left (show 100*(1+x)≤101 by grind) (le_of_lt p.pos)
  have l := mul_pos p.pos (show 0<1+x by grind)
  have g := mul_le_mul_of_nonneg_left (show 99≤100*(1+y) by grind) (le_of_lt l)
  have k := mul_le_mul_of_nonneg_left (show 100*(1+y)≤101 by grind) (le_of_lt l)
  grind

namespace Stage
variable {f : Stage R}
def rate (f : Stage R) (n : Nat) (y : R) := (f.reflect n (real y)).re
def advance (f : Stage R) (n : Nat) (y a : R) := a*transmit f.coeff (y*f.next.rate n y)
theorem Good.rateCap (p : f.Good n) (i : 0≤y) (j : y≤1) :
    -1≤512*f.rate n y ∧ 512*f.rate n y≤1 := by
  have h := p.tinyR (u:=real y) (by rw [magReal i];exact j)
  have := (coordinates (f.reflect n (real y))).1
  unfold rate;grind
theorem Good.mixCap (p : f.Good n) (i : 0≤y) (j : y≤1) (k : 0≤x) (l : x≤1) :
    -1≤512*(x*f.rate n y) ∧ 512*(x*f.rate n y)≤1 := by
  have h := p.rateCap i j
  have a := mul_le_mul_of_nonneg_left h.1 k
  have b := mul_le_mul_of_nonneg_left h.2 k
  grind
theorem Good.push (p : f.Good n) (i : 0≤y) (j : y≤1) (m : Forward a (f.budget n)) :
    Forward (f.advance n y a) (f.next.budget n) := by
  have h := p.step.mixCap i j i j
  exact m.step p.loss (f.next.nn n) (by grind) (by grind)
end Stage
#print axioms Stage.Good.push
end Optical

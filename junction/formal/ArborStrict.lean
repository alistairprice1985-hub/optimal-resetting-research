import ArborSpatial
import ArborAtoms
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Short.Green

theorem strict (p : 0<s) (r : 0<b) (v : 0≤x) (w : 0≤y)
    (l : y≤A*x) (z : c=x+s*y) (k : c^2≤b*y) : s*c<b := by
  by_cases a : 0<c
  · have t : 0<x := by
      by_cases j : 0<x
      · exact j
      have e : x=0 := by grind
      rw [e] at l
      have t : y=0 := by grind
      rw [e,t] at z; grind
    have e := mul_le_mul_of_nonneg_left k (le_of_lt p)
    have n := mul_pos t r
    have d := congrArg (fun u => b*u) z
    apply (mul_lt_mul_iff_of_pos_right a).mp
    grind
  have := mul_nonneg (le_of_lt p) (show 0≤ -c by grind)
  grind

theorem strictGreen {V : Type} (p : Arm V R) (hs : 0<s)
    (l : 0<p.loss s) : s*p.energy s<p.loss s :=
  strict hs l (p.a.nonneg _) (p.b.nonneg _) (p.op (p.g s))
    (p.next s (le_of_lt hs) (p.g s)).symm (p.b.cs (p.f s) (p.g s))

theorem blank (p : 0<s) (q : 0≤a) (r : 0≤c) (k : c^2≤0*y) (b : a^3≤3*K*0) :
    Weights s a 0 c := by
  have m : a=0 := by
    by_cases g : 0<a
    · have := mul_pos g (mul_pos g g)
      grind
    grind
  have n : c=0 := by
    by_cases g : 0<c
    · have := mul_pos g g
      grind
    grind
  obtain ⟨t,l,e⟩ := Short.RI.splitTol (show 0<(1:R) by grind) (show 0<s+1 by grind)
  exact ⟨t,t,0,0,l,l,by grind,by grind,le_refl _,le_refl _,by grind,by grind,by grind⟩

theorem solverAtoms {p : Short.RI.Segment ρ L K} (d : Solver p) (hs : 0<s) :
    Weights s (d.model.rho s) (d.model.loss s) (d.model.energy s) := by
  let m := d.model
  have a := m.tail (le_of_lt hs)
  have h : 0≤m.rho s := a.nn
  have j : 0≤m.loss s := m.b.nonneg _
  have g : 2*m.loss s^2≤m.rho s*(2*m.energy s) := by
    have u := a.moment
    change 2*(-m.loss s)^2≤m.rho s*(2*m.energy s) at u
    grind
  have c : m.rho s^3≤3*K*m.loss s := by
    have u := YLow.spatialCube (le_of_lt p.bound) (spatial d hs)
    change m.rho s^3≤3*K* -(-m.loss s) at u
    grind
  by_cases l : 0<m.loss s
  · have t : 0<m.rho s := by
      by_cases q : 0<m.rho s
      · exact q
      have e : m.rho s=0 := by grind
      rw [e] at g
      have := mul_pos l l
      grind
    exact atoms hs t l (by grind) (strictGreen m hs l)
  have k : m.loss s=0 := by grind
  have b := m.b.cs (m.f s) (m.g s)
  change m.energy s^2 ≤ m.loss s*m.B (m.g s) (m.g s) at b
  have e : 0≤2*m.energy s := a.cvx
  change Weights s (m.rho s) (m.loss s) (m.energy s)
  rw [k] at c b ⊢
  exact blank hs h (by grind) b c

#print axioms solverAtoms

end Arbor

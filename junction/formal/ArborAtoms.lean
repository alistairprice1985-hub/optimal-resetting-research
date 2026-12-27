import ArborCut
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

structure Weights (s a b c : R) : Prop where
  data : ∃ x y u v, 0<x ∧ 0<y ∧ s*x<1 ∧ s*y<1 ∧ 0≤u ∧ 0≤v ∧
    u+v=a ∧ u*x+v*y=b ∧ u*x^2+v*y^2=c

theorem solveScalar (p : 0<a) (b : R) : ∃ x, x*a=b :=
  ⟨b*a⁻¹,by rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]⟩

theorem chooseLeft (p : 0<s) (q : 0<a) (r : 0<b) (l : s*c<b) :
    ∃ x, 0<x ∧ s*x<1 ∧ x*a<b ∧ x*a<b-s*c := by
  obtain ⟨u,v,i,j⟩ := smaller r (show 0<b-s*c by grind)
  obtain ⟨x,k⟩ := solveScalar (show 0<a+s*u by have := mul_pos p v; grind) u
  have h : 0<x := by
    apply (mul_lt_mul_iff_of_pos_right (show 0<a+s*u by have := mul_pos p v; grind)).mp
    rw [k]; grind
  have m := mul_pos h q
  have := mul_pos h (mul_pos p v)
  exact ⟨x,h,(mul_lt_mul_iff_of_pos_right v).mp (by grind),by grind,by grind⟩

theorem atoms (p : 0<s) (q : 0<a) (r : 0<b) (g : b^2≤a*c) (l : s*c<b) :
    Weights s a b c := by
  obtain ⟨x,k,u,j,m⟩ := chooseLeft p q r l
  obtain ⟨y,v⟩ := solveScalar (show 0<b-x*a by grind) (c-x*b)
  have w : b≤y*a := by
    have := congrArg (fun z => a*z) v
    apply (mul_le_mul_iff_of_pos_right (show 0<b-x*a by grind)).mp
    grind
  have t : x<y := (mul_lt_mul_iff_of_pos_right q).mp (lt_of_lt_of_le j w)
  have e : s*y<1 := by
    have := congrArg (fun z => s*z) v
    have := mul_pos (mul_pos p k) r
    apply (mul_lt_mul_iff_of_pos_right (show 0<b-x*a by grind)).mp
    grind
  have d : 0<y-x := by grind
  obtain ⟨B,h⟩ := solveScalar d (b-x*a)
  have B1 : 0≤B := (mul_le_mul_iff_of_pos_right d).mp (by rw [h]; grind)
  have B2 : B≤a := (mul_le_mul_iff_of_pos_right d).mp (by rw [h]; grind)
  have := congrArg (fun z => (y+x)*z) h
  exact ⟨x,y,a-B,B,k,lt_trans k t,u,e,by grind,B1,by grind,by grind,by grind⟩

#print axioms atoms

end Arbor

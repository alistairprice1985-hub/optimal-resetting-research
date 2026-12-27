import DiskSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {P Q : Nat → Plane R} {m : Nat} {F : Plane R} {u : Nat → R}

theorem Ladder.hol (h : Ladder P Q x y m) : Hol (P m) (Q m) x y := by
  obtain ⟨d,p,e⟩ := (h.step m (by omega)).and
    ((h.step (m+1) (by omega)).and (h.step (m+2) (by omega)))
  have ep := h.last.at.1
  have eq := h.last.at.2
  refine ⟨P (m+1) x y,P (m+2) x y,Q (m+1) x y,Q (m+2) x y,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · obtain ⟨r,q,w,b,f⟩ := restrict ep true
    obtain ⟨δ,k,l,o⟩ := smaller p q
    refine ⟨δ,k,w,b,?_⟩
    intro t a v
    obtain ⟨⟨l1,_⟩,⟨l2,_⟩,⟨l3,_⟩⟩ := e (x+t) y (by unfold Close; grind) (center p _)
    simp only [Semiring.add_zero]
    rw [l1,l2,l3,f _ (by grind) (by grind)]
    simp only [if_true]; grind
  · obtain ⟨r,q,w,b,f⟩ := restrict eq false
    obtain ⟨δ,k,l,o⟩ := smaller p q
    refine ⟨δ,k,w,b,?_⟩
    intro t a v
    obtain ⟨⟨l1,_⟩,⟨_,l2⟩,⟨l3,_⟩⟩ := e x (y+t) (center p _) (by unfold Close; grind)
    simp only [Semiring.add_zero]
    rw [l1,l2,l3,f _ (by grind) (by grind)]
    simp only [Bool.false_eq_true,if_false]; grind
  · obtain ⟨r,q,w,b,f⟩ := restrict eq true
    obtain ⟨δ,k,l,o⟩ := smaller p q
    refine ⟨δ,k,w,b,?_⟩
    intro t a v
    obtain ⟨⟨_,l1⟩,⟨_,l2⟩,⟨_,l3⟩⟩ := e (x+t) y (by unfold Close; grind) (center p _)
    simp only [Semiring.add_zero]
    rw [l1,l2,l3,f _ (by grind) (by grind)]
    simp only [if_true]; grind
  obtain ⟨r,q,w,b,f⟩ := restrict ep false
  obtain ⟨δ,k,l,o⟩ := smaller p q
  refine ⟨δ,k,_,b.neg,?_⟩
  intro t a v
  obtain ⟨⟨_,l1⟩,⟨l2,_⟩,⟨_,l3⟩⟩ := e x (y+t) (center p _) (by unfold Close; grind)
  simp only [Semiring.add_zero]
  rw [l1,l2,l3,f _ (by grind) (by grind)]
  simp only [Bool.false_eq_true,if_false]; grind

theorem Series.localData (h : Series F x y m) (ord : m = 0 ∨ y = 0) :
    ∃ g, Near x y (fun i j => Cont g i j ∧ F i j = (rad x i j)^m * g i j) ∧ LogJet g x y := by
  obtain ⟨P,Q,l,e⟩ := h
  refine ⟨norm (P m) (Q m),?_,l.hol.jet⟩
  apply ((e.and (l.divide m (by omega))).and (l.cont m (by omega))).imp
  intro i j v
  refine ⟨v.2.1.sq.add v.2.2.sq,?_⟩
  rw [v.1.1,v.1.2]
  by_cases h : y=0
  · rw [h,show j-(0:R)=j by grind]; rfl
  have t : m = 0 := by grind
  rw [t]; simp only [Semiring.pow_zero]

#print axioms Ladder.hol

end DiskProof

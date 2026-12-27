import DiskProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {g h f F : Plane R} {u : Nat → R} {P : R → R → Prop}

theorem Near.at (m : Near x y P) : P x y := by
  obtain ⟨d,k,h⟩ := m
  exact h x y (center k _) (center k _)

theorem Near.open (m : Near x y P) : Near x y (fun a b => Near a b P) := by
  obtain ⟨d,k,h⟩ := m
  obtain ⟨t,p,l,_⟩ := smaller k k
  refine ⟨t,p,?_⟩
  intro a b i j
  refine ⟨d-t,by grind,?_⟩
  intro u v f g
  unfold Close at *
  exact h _ _ (by grind) (by grind)

theorem Near.off (h : Near x y P) : ∃ a b, b ≠ 0 ∧ P a b := by
  by_cases p : y = 0
  · obtain ⟨d,q,m⟩ := h
    obtain ⟨s,t,u,_⟩ := smaller q q
    exact ⟨x,s,by grind,m x s (center q _) (by unfold Close; grind)⟩
  exact ⟨x,y,p,h.at⟩

theorem Cont.localEq (k : Cont f x y) (e : Near x y (fun i j => f i j = g i j)) :
    Cont g x y := by
  intro a b
  apply ((k a b).and e).imp
  intro i j t
  rw [←e.at,←t.2]
  exact t.1

theorem Taylor.localEq {u v : R → R} (k : Taylor u a b)
    (p : 0 < d) (e : ∀ t, -d < t → t < d → u t = v t) : Taylor v a b := by
  obtain ⟨r,q,W,bw,m⟩ := k
  obtain ⟨s,t,h,l⟩ := smaller p q
  refine ⟨s,t,W,bw,?_⟩
  intro w x y
  rw [←e w (by grind) (by grind),←e 0 (by grind) p]
  exact m w (by grind) (by grind)

theorem LogJet.localEq (k : LogJet f x y) (e : Near x y (fun i j => f i j = g i j)) :
    LogJet g x y := by
  obtain ⟨a,b,c,d,⟨q,s⟩,h⟩ := k
  have t := e.at
  obtain ⟨r,p,m⟩ := e
  refine ⟨a,b,c,d,⟨q.localEq p ?_,s.localEq p ?_⟩,by rw [←t,h]⟩
  · intro w v l; exact m _ _ (by unfold Close; grind) (center p _)
  intro w v l; exact m _ _ (center p _) (by unfold Close; grind)

def Chart (r : R) (u : Nat → R) (n : Nat) (F g : Plane R) (x y : R) :=
  Cont g x y ∧ Near x y (fun i j => F i j = Num r u n i j * g i j)

theorem Chart.unique (p : 0 < r) (k : Chart r u n F g x y) (l : Chart r u n F h x y) :
    g x y = h x y := by
  have aux : ∀ a b : Plane R, Chart r u n F a x y → Chart r u n F b x y →
      ¬ a x y < b x y := by
    intro a b s t q
    have lt := ((s.1.sub t.1).upper (show a x y - b x y < 0 by grind))
    obtain ⟨i,j,w,e,f,d⟩ := (lt.and (s.2.and t.2)).off
    have := mul_lt_mul_of_pos_left (show a i j < b i j by grind) (Num.pos p w i u n)
    grind
  have := aux g h k l
  have := aux h g l k
  grind

open Classical in
noncomputable def glue (r : R) (u : Nat → R) (n : Nat) (F : Plane R) : Plane R :=
  fun x y => if h : ∃ g, Chart r u n F g x y then (Classical.choose h) x y else 0

theorem Chart.glueEq (p : 0 < r) (k : Chart r u n F g x y) :
    g x y = glue r u n F x y := by
  have h : ∃ g, Chart r u n F g x y := ⟨g,k⟩
  rw [glue,dif_pos h]
  exact Chart.unique p k (Classical.choose_spec h)

/-- Local analytic divisibility yields a single well-defined regular quotient. -/
theorem patch (p : 0 < r) (data : ∀ x y, rad Z x y ≤ r^2 →
    ∃ g, Near x y (fun i j => Cont g i j ∧ F i j = Num r u n i j*g i j) ∧
      (rad Z x y < r^2 → LogJet g x y)) :
    Deflated Z r u n F := by
  have aux : ∀ x y, rad Z x y ≤ r^2 →
      ∃ g, Chart r u n F g x y ∧ Near x y (fun i j => g i j = glue r u n F i j) ∧
        (rad Z x y < r^2 → LogJet g x y) := by
    intro x y h
    obtain ⟨g,l,t⟩ := data x y h
    have ru := l.imp (Q:=fun i j => F i j = Num r u n i j*g i j) (fun _ _ v => v.2)
    refine ⟨g,⟨l.at.1,ru⟩,?_,t⟩
    exact (l.and ru.open).imp (fun i j z => Chart.glueEq p ⟨z.1.1,z.2⟩)
  refine ⟨glue r u n F,⟨?_,?_⟩,?_⟩
  · intro x y h
    obtain ⟨g,l,t,_⟩ := aux x y h
    exact l.1.localEq t
  · intro x y h
    obtain ⟨g,_,t,z⟩ := aux x y (by grind)
    exact (z h).localEq t
  intro x y h
  obtain ⟨g,l,t,_⟩ := aux x y h
  rw [←t.at]; exact l.2.at

#print axioms patch

end DiskProof

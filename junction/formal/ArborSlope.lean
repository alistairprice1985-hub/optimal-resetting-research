import ArborCompact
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

theorem up (p : Pr L F f) (hc : CompleteUnit R) (a1 : 0≤x) (a2 : x≤y) (a3 : y≤L)
    (b : ∀ z, x≤z → z≤y → f z≤a) : F y-F x ≤ (y-x)*a := by
  obtain ⟨K,_,l⟩ := p.ok.bound
  exact (p.increment hc a1 a2 a3 (x:=-K) (y:=a) (fun z i j =>
    ⟨(l z ⟨le_trans a1 i,le_trans j a3⟩).1,b z i j⟩)).2

theorem down (p : Pr L F f) (hc : CompleteUnit R) (a1 : 0≤x) (a2 : x≤y) (a3 : y≤L)
    (b : ∀ z, x≤z → z≤y → a≤f z) : (y-x)*a ≤ F y-F x := by
  obtain ⟨K,_,l⟩ := p.ok.bound
  exact (p.increment hc a1 a2 a3 (x:=a) (y:=K) (fun z i j =>
    ⟨b z i j,(l z ⟨le_trans a1 i,le_trans j a3⟩).2⟩)).1

structure Edge (L : R) (F f : R → R) : Prop where
  length : 0≤L
  position : Pr L F f
  curvature : ∃ g s, Pr L f g ∧ 0<s ∧ ∀ x, Inside L x → F x<0 → g x≤s*F x

def MinAt (L : R) (F : R → R) (x : R) :=
  Inside L x ∧ F x<0 ∧ ∀ y, Inside L y → F x≤F y

theorem Edge.fall (h : Edge L F f) (hc : CompleteUnit R) (m : MinAt L F x) :
    ∃ d, 0<d ∧ ∀ y z, x-d<y → z<x+d → 0≤y → y<z → z≤L → f z<f y := by
  obtain ⟨g,s,t,u,e⟩ := h.curvature
  obtain ⟨a,p,q,_⟩ := smaller (show 0< -F x by have := m.2.1; grind) zero_lt_one
  obtain ⟨d,w,v⟩ := localHigh h.position hc m.1 (show F x< -a by grind)
  refine ⟨d,w,?_⟩
  intro y z l r k b j
  have t1 := up t hc k (le_of_lt b) j (a:=s*(-a)) (fun i f1 f2 => by
    have n : Inside L i := ⟨by grind,by grind⟩
    have i1 := v i n (by grind) (by grind)
    exact le_trans (e _ n (by grind)) (mul_le_mul_of_nonneg_left (le_of_lt i1) (le_of_lt u)))
  have := mul_pos (show 0<z-y by grind) (mul_pos u p)
  grind

theorem Edge.right (h : Edge L F f) (hc : CompleteUnit R) (m : MinAt L F x)
    (i : x<L) : 0<f x := by
  obtain ⟨d,w,e⟩ := h.fall hc m
  obtain ⟨b,p,q,j⟩ := smaller w (show 0<L-x by grind)
  obtain ⟨a,t,l,_⟩ := smaller p w
  have k := m.1.1
  have fx := e x (x+a) (by grind) (by grind) k (by grind) (by grind)
  have m1 := up h.position hc k (show x≤x+a by grind) (by grind) (a:=f x)
    (fun y i r => by
      by_cases z : x=y
      · grind
      exact le_of_lt (e x y (by grind) (by grind) k (by grind) (by grind)))
  have m2 := up h.position hc (show 0≤x+a by grind) (show x+a≤x+b by grind)
    (by grind) (a:=f (x+a)) (fun y i r => by
      by_cases z : x+a=y
      · grind
      exact le_of_lt (e (x+a) y (by grind) (by grind) (by grind) (by grind) (by grind)))
  have := m.2.2 (x+b) ⟨by grind,by grind⟩
  by_cases z : 0<f x
  · exact z
  have := mul_nonneg (le_of_lt t) (show 0≤ -f x by grind)
  have := mul_pos (show 0<b-a by grind) (show 0< -f (x+a) by grind)
  grind

theorem Edge.left (h : Edge L F f) (hc : CompleteUnit R) (m : MinAt L F x)
    (i : 0<x) : f x<0 := by
  obtain ⟨d,w,e⟩ := h.fall hc m
  obtain ⟨b,p,q,j⟩ := smaller w i
  obtain ⟨a,t,l,_⟩ := smaller p w
  have k := m.1.2
  have fx := e (x-a) x (by grind) (by grind) (by grind) (by grind) k
  have m1 := down h.position hc (show 0≤x-a by grind) (show x-a≤x by grind) k
    (a:=f x) (fun y i r => by
      by_cases z : x=y
      · grind
      exact le_of_lt (e y x (by grind) (by grind) (by grind) (by grind) k))
  have m2 := down h.position hc (show 0≤x-b by grind) (show x-b≤x-a by grind)
    (by grind) (a:=f (x-a)) (fun y i r => by
      by_cases z : x-a=y
      · grind
      exact le_of_lt (e y (x-a) (by grind) (by grind) (by grind) (by grind) (by grind)))
  have := m.2.2 (x-b) ⟨by grind,by grind⟩
  by_cases z : f x<0
  · exact z
  have := mul_nonneg (le_of_lt t) (show 0≤ f x by grind)
  have := mul_pos (show 0<b-a by grind) (show 0< f (x-a) by grind)
  grind

#print axioms Edge.right

end Arbor

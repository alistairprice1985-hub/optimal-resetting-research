import VolBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g : R → R} {x y z t s A B : R}

/-- Lower sums on [0,x], with arbitrary finite partitions and arbitrary
lower bounds on individual closed pieces. -/
inductive Lower (f : R → R) : R → R → Prop
  | start : Lower f 0 0
  | step {a b s t : R} : Lower f a s → a ≤ b →
    (∀ v, a ≤ v → v ≤ b → t ≤ f v) → Lower f b (s+(b-a)*t)

theorem Lower.nn (h : Lower f x t) : 0 ≤ x := by
  induction h with
  | start => exact le_refl _
  | step _ e _ ih => exact le_trans ih e

theorem Lower.high (h : Lower f x t) (q : ∀ y, Inside x y → f y ≤ A) : t ≤ x*A := by
  induction h with
  | start => grind
  | @step a b s v h e l ih =>
    have z := ih (fun y hy => q _ ⟨hy.1,le_trans hy.2 e⟩)
    have j := le_trans (l a (le_refl _) e) (q a ⟨h.nn,e⟩)
    have := mul_le_mul_of_nonneg_left j (show 0 ≤ b-a by grind)
    grind

def Integral (f : R → R) (x A : R) :=
  (∀ t, Lower f x t → t ≤ A) ∧ ∀ z, (∀ t, Lower f x t → t ≤ z) → A ≤ z

theorem bounded (hc : CompleteUnit R) (p : D f g) (hx : 0 ≤ x) :
    ∃ m M, ∀ y, Inside x y → m ≤ f y ∧ f y ≤ M := by
  by_cases e : x=0
  · exact ⟨f 0,f 0,fun y h => by rw [show y=0 by obtain ⟨_,_⟩ := h; grind]; grind⟩
  have l : 0 < x := by grind
  obtain ⟨u,_,_,t⟩ := p.minimum hc (le_refl _) l
  obtain ⟨v,_,_,z⟩ := ((D.const 0).sub p).minimum hc (le_refl _) l
  refine ⟨f u,f v,fun y h => ⟨t _ h.1 h.2,?_⟩⟩
  have := z y h.1 h.2
  grind

theorem integralExists (hc : CompleteUnit R) (p : D f g) (hx : 0 ≤ x) :
    ∃ A, Integral f x A := by
  obtain ⟨m,M,b⟩ := bounded hc p hx
  let v := 0+(x-0)*m
  have l : Lower f x v := Lower.step .start hx (fun y u i => (b y ⟨u,i⟩).1)
  have t := l.high (fun y h => (b y h).2)
  obtain ⟨a,u,j⟩ := High.boundedLub hc (fun z => 0 ≤ z ∧ Lower f x (z+v))
    ⟨le_refl _,by rw [show 0+v=v by grind]; exact l⟩
    (show 0 < 1+x*M-v by grind) (by
      rintro z ⟨w,h⟩
      have := h.high (fun y h => (b y h).2)
      exact ⟨w,by grind⟩)
  refine ⟨a+v,?_,?_⟩
  · intro r h
    have := u 0 ⟨le_refl _,by rw [show 0+v=v by grind]; exact l⟩
    by_cases e : v ≤ r
    · have := u (r-v) ⟨by grind,by rw [show r-v+v=r by grind]; exact h⟩
      grind
    grind
  intro r h
  have := j (r-v) (fun y hy => by have := h _ hy.2; grind)
  grind

theorem Integral.zero (p : Integral f 0 A) : A=0 := by
  have l := p.1 0 .start
  have t := p.2 0 (fun y h => by
    have v := h.high (A:=f 0) (by
      intro z h; obtain ⟨_,_⟩ := h; rw [show z=0 by grind]; exact le_refl _)
    grind)
  grind

theorem cut (p : Integral f x A) (hx : 0 ≤ x) (q : Lower f y t)
    (h : x ≤ y) (b : ∀ u, x ≤ u → u ≤ y → f u ≤ B) : t ≤ A+(y-x)*B := by
  induction q with
  | start =>
    have e : x=0 := by grind
    subst x; have := p.zero; grind
  | @step a c s v l e k ih =>
    by_cases u : x ≤ a
    · have z := ih u (fun t v j => b _ v (le_trans j e))
      have t := le_trans (k a (le_refl _) e) (b _ u e)
      have := mul_le_mul_of_nonneg_left t (show 0 ≤ c-a by grind)
      grind
    have z := p.1 _ (Lower.step (t:=v) l (by grind)
      (fun t y j => k t y (le_trans j h)))
    have t := le_trans (k x (by grind) h) (b x (le_refl _) h)
    have := mul_le_mul_of_nonneg_left t (show 0 ≤ c-x by grind)
    grind

theorem interval (p : Integral f x A) (q : Integral f y B) (hx : 0 ≤ x) (h : x ≤ y)
    (b : ∀ u, x ≤ u → u ≤ y → s ≤ f u ∧ f u ≤ t) :
    (y-x)*s ≤ B-A ∧ B-A ≤ (y-x)*t := by
  have a := p.2 (B-(y-x)*s) (by
    intro u l
    have := q.1 _ (Lower.step (t:=s) l h (fun v w e => (b v w e).1))
    grind)
  have c := q.2 (A+(y-x)*t) (fun _ d => cut p hx d h (fun v w e => (b v w e).2))
  grind

#print axioms integralExists
#print axioms interval
end Short.Vol

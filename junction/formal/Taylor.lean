import TaylorDiff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a : Nat → R} {r h m : R}
variable {A : R → R} {X : R → Jet R}

theorem Represents.low (f : Represents a A) (hr : 0 ≤ r) : a 0 ≤ A r := by
  have e := (f r hr).1 1
  simp only [Moments.partialSum,term,Semiring.pow_zero] at e
  grind

theorem Represents.two (f : Represents a A) (hr : 0 ≤ r) : a 0+a 1*r ≤ A r := by
  have e := (f r hr).1 2
  simp only [Moments.partialSum,term,Semiring.pow_succ,Semiring.pow_zero] at e
  grind

theorem Represents.zero (f : Represents a A) (p : Entire a) : A 0=a 0 := by
  have step (n : Nat) : Moments.partialSum (term a 0) (n+1)=a 0 := by
    induction n with
    | zero => simp only [Moments.partialSum,term,Semiring.pow_zero]; grind
    | succ n ih =>
      rw [Moments.partialSum,ih]
      unfold term; rw [Semiring.pow_succ]; grind
  apply le_antisymm _ (f.low (le_refl _))
  apply (f 0 (le_refl _)).2
  intro n
  cases n with
  | zero => exact p.nn 0
  | succ n => rw [step]; exact le_refl _

theorem Entire.represent (hc : CompleteUnit R) (p : Entire a) : ∃ F, Represents a F := by
  classical
  let F := fun r : R => if h : 0 ≤ r then Classical.choose (p.value hc h) else 0
  refine ⟨F,?_⟩
  intro r hr
  unfold F
  rw [dif_pos hr]
  exact Classical.choose_spec (p.value hc hr)

structure Realizes (a : Nat → R) (X : R → Jet R) : Prop where
  curve : Curve X
  val : Represents a (fun r => (X r).v)
  grad : Represents (delta a) (fun r => (X r).d)
  second : Represents (delta (delta a)) (fun r => (X r).dd)
  at0 : (X 0).v=a 0 ∧ (X 0).d=a 1
  signs : ∀ r, 0 ≤ r → a 0 ≤ (X r).v ∧ 0 ≤ (X r).v ∧ 0 ≤ (X r).d ∧ 0 ≤ (X r).dd

theorem Entire.realize (hc : CompleteUnit R) (p : Entire a) : ∃ X, Realizes a X := by
  obtain ⟨F,f⟩ := p.represent hc
  obtain ⟨G,g⟩ := p.derived.represent hc
  obtain ⟨H,v⟩ := p.derived.derived.represent hc
  have d0 : G 0=a 1 := by
    rw [g.zero p.derived]
    unfold delta
    rw [Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  refine ⟨fun r => ⟨F r,G r,H r⟩,⟨derive hc p f g,derive hc p.derived g v⟩,f,g,v,
    ⟨f.zero p,d0⟩,?_⟩
  intro r hr
  exact ⟨f.low hr, (f r hr).1 0, (g r hr).1 0, (v r hr).1 0⟩

theorem Realizes.factor (p : Realizes a X) (c : a 0 ≤ 12*a 1) : PathFactor X := by
  exact ⟨p.curve,by rw [p.at0.1,p.at0.2]; exact c,fun r hr => (p.signs r hr).2⟩

theorem Realizes.mean (p : Realizes a X) (nn : 0 ≤ a 0)
    (c : 1 ≤ 24*a 1) (d : 0 < a 2) : PathMean X := by
  refine ⟨p.curve,?_,?_⟩
  · intro r hr
    have := p.val.two hr
    have := mul_le_mul_of_nonneg_right c hr
    grind
  intro r hr
  have z : 0 < delta (delta a) 0 := by
    simp only [delta,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  exact ⟨(p.signs r hr).2.2.1,lt_of_lt_of_le z (p.second.low hr)⟩

theorem pathFactor (hc : CompleteUnit R) (p : Entire a) (c : a 0 ≤ 12*a 1) :
    ∃ X, PathFactor X ∧ Realizes a X := by
  obtain ⟨X,t⟩ := p.realize hc
  exact ⟨X,t.factor c,t⟩

theorem pathMean (hc : CompleteUnit R) (p : Entire a) (c : 1 ≤ 24*a 1) (d : 0 < a 2) :
    ∃ X, PathMean X ∧ Realizes a X := by
  obtain ⟨X,t⟩ := p.realize hc
  exact ⟨X,t.mean (p.nn 0) c d,t⟩

#print axioms pathFactor
#print axioms pathMean
end Short.Taylor

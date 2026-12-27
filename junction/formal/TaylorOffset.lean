import Taylor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a : Nat → R} {r h m : R}
variable {A P : R → R}

def shift (a : Nat → R) (i : Nat) := a (i+1)

theorem Entire.offset (p : Entire a) : Entire (shift a) := by
  refine ⟨fun i => p.nn _,?_⟩
  intro x hx
  obtain ⟨m,l⟩ := p.bound (x+1) (by grind)
  refine ⟨m,fun n => ?_⟩
  have h := l (n+1)
  rw [Count.sum_head] at h
  have b := p.pos (show 0 ≤ x+1 by grind) 0
  have s : Moments.partialSum (term (shift a) x) n ≤
      Moments.partialSum (fun i => term a (x+1) (i+1)) n := by
    apply Count.sum_mono
    intro i _
    have b := (md_bound hx i).2.2
    exact mul_le_mul_of_nonneg_left (le_trans b (High.pow_mono (by grind) (show i ≤ i+1 by omega))) (p.nn _)
  grind

theorem offsetSum (n : Nat) (a : Nat → R) (r : R) :
    Moments.partialSum (term a r) (n+1)=a 0+r*Moments.partialSum (term (shift a) r) n := by
  induction n with
  | zero => simp only [Moments.partialSum,term,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Moments.partialSum,ih,Moments.partialSum]
    unfold term shift
    rw [Semiring.pow_succ]; grind

theorem transferOffset (p : Entire a) (f : Represents a A) (g : Represents (shift a) P)
    (hr : 0 ≤ r) : A r=a 0+r*P r := by
  by_cases eq : r=0
  · rw [eq,f.zero p]; grind
  have pos : 0 < r := by grind
  apply le_antisymm
  · apply (f r hr).2
    intro n
    cases n with
    | zero =>
      have t : 0 ≤ P r := (g r hr).1 0
      rw [Moments.partialSum]
      have := p.nn 0
      have := mul_nonneg hr t
      grind
    | succ n =>
      rw [offsetSum]
      have := mul_le_mul_of_nonneg_left ((g r hr).1 n) hr
      grind
  have h : r*P r ≤ A r-a 0 := by
    apply High.mulSup (g r hr).2 pos
    intro n
    have h := (f r hr).1 (n+1)
    rw [offsetSum] at h
    grind
  grind

theorem offsetMean (hc : CompleteUnit R) (p : Entire a) (c : a 0=1)
    (l : 1 ≤ 24*a 2) (v : 0 < a 3) :
    ∃ A P, Represents a A ∧ Realizes (shift a) P ∧ PathMean P ∧
      ∀ r, 0 ≤ r → A r=1+r*(P r).v := by
  obtain ⟨A,h⟩ := p.represent hc
  obtain ⟨P,u,t⟩ := pathMean hc p.offset l v
  refine ⟨A,P,h,t,u,?_⟩
  intro r hr
  rw [transferOffset p h t.val hr,c]

#print axioms offsetMean
end Short.Taylor

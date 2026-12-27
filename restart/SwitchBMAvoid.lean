import SwitchBMTwice
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {i : Edge R} {cs : List R}

theorem twoAvoid (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (cp : 0<c) (h : Min (loss E μ) c t) (u : Tie (loss E μ) i) :
    ∃ x y, i.left<x ∧ x<y ∧ y<i.right ∧ x≠t ∧ y≠t ∧
      wr (bottomF E μ) (topF E μ) x=0 ∧ wr (bottomF E μ) (topF E μ) y=0 := by
  by_cases l : i.left<t ∧ t<i.right
  · have z : c=i.cost := by
      by_cases k : c<i.cost
      · have := cheaper e m cp k h.nonneg l.2 (h.best _ u.right.nonneg)
        have := u.right.best _ h.nonneg; grind
      by_cases j : i.cost<c
      · have := cheaper e m u.cp j u.left.nonneg l.1 (u.left.best _ h.nonneg)
        have := h.best _ u.left.nonneg; grind
      grind
    subst c
    have a : Tie (loss E μ) ⟨i.cost,i.left,t⟩ := ⟨cp,l.1,u.left,h⟩
    obtain ⟨x,y,p,q,r,f,g⟩ := two hc e m a
    change y<t at r
    exact ⟨x,y,p,q,lt_trans r l.2,by grind,by grind,f,g⟩
  obtain ⟨x,y,p,q,r,f,g⟩ := two hc e m u
  exact ⟨x,y,p,q,r,by grind,by grind,f,g⟩

theorem gatherAvoid (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (cp : 0<c) (h : Min (loss E μ) c t)
    (is : List (Edge R)) (o : is.Pairwise Before) (z : ∀ i∈is, Tie (loss E μ) i) :
    ∃ xs, Hit (wr (bottomF E μ) (topF E μ)) xs ∧ t∉xs ∧ xs.length=2*is.length ∧
      ∀ x∈xs, ∃ i∈is, i.left<x := by
  induction is with
  | nil => exact ⟨[],.empty _,by simp,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    obtain ⟨xs,v,avoid,k,f⟩ := ih b (fun j h => z j (by simp [h]))
    have u := z i (by simp)
    obtain ⟨x,y,l,t0,r,xt,yt,p,q⟩ := twoAvoid hc e m cp h u
    have g : ∀ s∈xs,y<s := by
      intro s h
      obtain ⟨j,n,w⟩ := f s h
      exact lt_trans (lt_of_lt_of_le r (tieOrder e m u (z _ (by simp [n])) (a _ n))) w
    refine ⟨x::y::xs,⟨?_,?_,?_⟩,by simp only [List.mem_cons]; grind,by simp; omega,?_⟩
    · simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨⟨t0,fun _ h => lt_trans t0 (g _ h)⟩,g,v.ord⟩
    · have := u.left.nonneg
      simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨by grind,by grind,v.pos⟩
    · simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨p,q,v.zero⟩
    intro s h
    rcases List.mem_cons.mp h with w|w
    · exact ⟨i,by simp,by grind⟩
    rcases List.mem_cons.mp w with d|d
    · exact ⟨i,by simp,by grind⟩
    obtain ⟨j,n,h⟩ := f s d
    exact ⟨j,by simp [n],h⟩

theorem noDouble (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (pos : ∀ a∈cs,0<a) (r : Realizes (loss E μ) cs) (k : μ.length=cs.length+1)
    (cp : 0<c) (w : Min (loss E μ) c t)
    (h : wr (bottomF E μ) (topF E μ) t=0)
    (z : der (wr (bottomF E μ) (topF E μ)) t=0) : False := by
  have d : Demand (loss E μ) cs (fun _ => True) := by
    intro c l
    obtain ⟨xs,v,o,y⟩ := r c (pos _ l)
    refine ⟨pos _ l,xs,v,o,?_⟩
    intro x j
    have p := (y x).mpr j
    exact ⟨trivial,p.nonneg,fun a _ => p.best a⟩
  obtain ⟨bs,j,b,_⟩ := pack d
  obtain ⟨u,o,g⟩ := flattenSpec bs j.1 j.2
  obtain ⟨xs,p,l,v,_⟩ := gatherAvoid hc e m cp w _ o (fun i n => (g i n).1)
  have := countTwice hc e m p (winnerPos e m cp w) h z l
  omega

#print axioms noDouble
end Switch.BM

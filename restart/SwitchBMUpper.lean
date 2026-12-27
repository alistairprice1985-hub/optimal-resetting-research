import SwitchBMContact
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


variable {i j : Edge R}

theorem bend (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) (l : 0<a) (h : a<b)
    (u : mid (miss E μ) q a=0) (v : mid (miss E μ) q b=0) :
    ∃ x, a<x ∧ x<b ∧ wr (bottomF E μ) (topF E μ) x=0 := by
  have d := missNice e m.valid
  obtain ⟨x,z,y,r⟩ := cross hc h (d.midN _) d.sqN (by
    intro t lt _
    change bottomF E μ t≠0
    have := bottomPos e m (lt_of_lt_of_le l lt); grind) u v
  refine ⟨x,z,y,?_⟩
  rw [←peakMiss e m.valid]
  change wr (sq (miss E μ)) _ _=_
  rw [d.second q,r]; grind

theorem two (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (u : Tie (loss E μ) i) :
    ∃ x y, i.left<x ∧ x<y ∧ y<i.right ∧
      wr (bottomF E μ) (topF E μ) x=0 ∧ wr (bottomF E μ) (topF E μ) y=0 := by
  have d := missNice e m.valid
  have l := winnerPos e m u.cp u.left
  have t := u.left.best _ u.right.nonneg
  have v := u.right.best _ u.left.nonneg
  unfold loss at t v
  obtain ⟨p,g⟩ := contact e m u.cp u.left rfl
  obtain ⟨q,f⟩ := contact e m u.cp u.right (q:=score E μ i.cost i.left) (by grind)
  obtain ⟨z,a,b,h⟩ := cross hc u.lt (d.gapN _ _) d (by
    intro t lt _; have := missPos e m (lt_of_lt_of_le l lt); grind) p q
  have zp := lt_trans l a
  rw [d.first] at h
  have j : mid (miss E μ) (score E μ i.cost i.left*i.cost+1) z=0 := by
    have : z≠0 := by grind
    grind
  obtain ⟨x,k,w,y⟩ := bend hc e m l a g j
  obtain ⟨r,n,o,s⟩ := bend hc e m zp b j f
  exact ⟨x,r,k,lt_trans w n,o,y,s⟩

theorem tieOrder (e : Exponential E) (m : Law μ) (u : Tie (loss E μ) i)
    (v : Tie (loss E μ) j) (o : Before i j) : i.right≤j.left := by
  rcases o with t|t
  · by_cases h : j.left<i.right
    · have := cheaper e m v.cp t v.left.nonneg h (v.left.best _ u.right.nonneg)
      have := u.right.best _ v.left.nonneg; grind
    grind
  exact t.2

theorem gather (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (is : List (Edge R)) (o : is.Pairwise Before) (z : ∀ i∈is, Tie (loss E μ) i) :
    ∃ xs, Hit (wr (bottomF E μ) (topF E μ)) xs ∧ xs.length=2*is.length ∧
      ∀ x∈xs, ∃ i∈is, i.left<x := by
  induction is with
  | nil => exact ⟨[],.empty _,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    obtain ⟨xs,v,k,f⟩ := ih b (fun j h => z j (by simp [h]))
    have u := z i (by simp)
    obtain ⟨x,y,l,t,r,p,q⟩ := two hc e m u
    have g : ∀ s∈xs,y<s := by
      intro s h
      obtain ⟨j,n,w⟩ := f s h
      exact lt_trans (lt_of_lt_of_le r (tieOrder e m u (z _ (by simp [n])) (a _ n))) w
    refine ⟨x::y::xs,⟨?_,?_,?_⟩,by simp; omega,?_⟩
    · simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨⟨t,fun _ h => lt_trans t (g _ h)⟩,g,v.ord⟩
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

theorem capacity (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) :
    Capacity (loss E μ) (μ.length-1) := by
  intro bs d
  obtain ⟨k,o,z⟩ := flattenSpec bs d.1 d.2
  obtain ⟨xs,h,a,_⟩ := gather hc e m _ o (fun _ i => (z _ i).1)
  have := count hc e m h; omega

#print axioms capacity
end Switch.BM

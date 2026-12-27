import SwitchBMRate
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

variable {xs : List R}

theorem Hit.insert (d : Hit f xs) (l : 0<t) (h : f t=0) (w : t∉xs) :
    ∃ ys, Hit f ys ∧ ys.length=xs.length+1 ∧ t∈ys := by
  obtain ⟨ys,o,k,m⟩ := SerialGraph.orderedInsert d.ord t w
  refine ⟨ys,⟨o,?_,?_⟩,k,(m _).mpr (.inl rfl)⟩
  · intro x p; rcases (m _).mp p with rfl|z
    · exact l
    exact d.pos _ z
  intro x p; rcases (m _).mp p with rfl|z
  · exact h
  exact d.zero _ z

theorem avoidRoots (hc : CompleteUnit R) (nf : Nice f) (nu : Nice u)
    (nz : ∀ x, 0<x → u x≠0) (d : Hit f (a::xs)) (k : t≤a ∨ t∈xs) :
    ∃ ys, Hit (wr u f) ys ∧ ys.length=xs.length ∧ t∉ys ∧ ∀ x∈ys, a<x := by
  induction xs generalizing a with
  | nil => exact ⟨[],.empty _,rfl,by simp,by simp⟩
  | cons b xs ih =>
    have ab := (List.pairwise_cons.mp d.ord).1 b (by simp)
    have ap := d.pos a (by simp)
    have j : t≤a ∨ b≤t := by
      rcases k with k|k
      · exact .inl k
      rcases List.mem_cons.mp k with rfl|k
      · exact .inr (le_refl _)
      exact .inr (le_of_lt ((List.pairwise_cons.mp d.rest.ord).1 _ k))
    obtain ⟨ys,h,l,g,p⟩ := ih d.rest (by rw [List.mem_cons] at k; grind)
    obtain ⟨z,u0,u1,q⟩ := cross hc ab nf nu (fun _ h _ => nz _ (lt_of_lt_of_le ap h))
      (d.zero a (by simp)) (d.zero b (by simp))
    have v : ∀ y∈ys, z<y := fun y m => lt_trans u1 (p y m)
    refine ⟨z::ys,⟨List.pairwise_cons.mpr ⟨v,h.ord⟩,?_,?_⟩,by simp [l],
      by rw [List.mem_cons]; grind,?_⟩
    · intro x m; rcases List.mem_cons.mp m with rfl|m
      · exact lt_trans ap u0
      exact h.pos _ m
    · intro x m; rcases List.mem_cons.mp m with rfl|m
      · exact q
      exact h.zero _ m
    intro x m; rcases List.mem_cons.mp m with rfl|m
    · exact u0
    exact lt_trans ab (p _ m)

theorem twoMore (hc : CompleteUnit R) (nf : Nice f) (nu : Nice u)
    (nz : ∀ x, 0<x → u x≠0) (d : Hit f xs) (l : 0<t) (h : f t=0)
    (z : der f t=0) (w : t∉xs) :
    ∃ ys, Hit (wr u f) ys ∧ ys.length=xs.length+1 := by
  obtain ⟨rs,g,k,m⟩ := d.insert l h w
  cases rs with
  | nil => simp at m
  | cons a rs =>
    obtain ⟨ys,p,j,v,_⟩ := avoidRoots hc nf nu nz g (t:=t) (by rw [List.mem_cons] at m; grind)
    obtain ⟨zs,q,b,_⟩ := p.insert l (by unfold wr; rw [h,z]; grind) v
    exact ⟨zs,q,by rw [List.length_cons] at k; omega⟩

theorem countTwice (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (d : Hit (wr (bottomF E μ) (topF E μ)) xs) (l : 0<t)
    (h : wr (bottomF E μ) (topF E μ) t=0)
    (z : der (wr (bottomF E μ) (topF E μ)) t=0) (w : t∉xs) :
    xs.length+2<2*μ.length := by
  have p : Sweep E μ [bottomF E μ] 0 false := by
    have n := tailNice e m.valid 0
    rw [tailZero e m] at n
    refine ⟨le_refl _,.single n (fun _ l => by have := bottomPos e m l; grind),by simp,?_,?_⟩
    · rw [tailZero e m]; exact kills [] _
    intros; exact ⟨[],rfl,by simp,by simp⟩
  have b := supply hc e m
  cases μ with
  | nil => exact False.elim (m.ne rfl)
  | cons i ν =>
    have q := p.next b m.valid.head.1
    obtain ⟨ys,j,y⟩ := twoMore hc (p.good.preserves (topNice e _))
      (p.good.preserves (tailNice e m.valid i.1))
      (fun _ l => p.nextNonzero b m.valid.head.1 l) d l h z w
    change Hit (run ([bottomF E (i::ν)]++[run [bottomF E (i::ν)] (tail E (i::ν) i.1)])
          (topF E (i::ν))) ys at j
    by_cases u : ν=[]
    · subst ν
      rw [runTop e q.good] at j
      have zz := j.under (by
        intro s k
        have r := q.pivot b k
        change i.2*(i.1*_) + run _ (fun _ => 0) s ≠ 0
        rw [q.good.zero]; dsimp only
        have : i.1≠0 := by have := m.valid.head.1; grind
        have : i.2≠0 := by have := m.valid.head.2; grind
        grind)
      omega
    obtain ⟨zs,f,c⟩ := reduce hc q.good (topNice e _) j ((atomPair e).sec i.1)
      (fun _ l => q.pivot b l)
    have v := q.finish b
    rw [runTop e v.good,kills] at f
    have g := List.pairwise_cons.mp m.ordered
    have := v.bound hc b m.valid.tail g.2 g.1 u (f.shift (by intros; grind))
    simp; omega

#print axioms countTwice
end Switch.BM

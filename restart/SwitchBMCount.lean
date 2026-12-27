import SwitchBMSupply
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

theorem Sweep.finish (b : Supply E μ) (p : Sweep E μ ws a true) :
    Sweep E μ (ws++[run ws (atom E a)]) a false := by
  let u := run ws (atom E a)
  have g : Good [u] := Good.single (p.good.preserves ((atomPair b.exp).sec a))
    (fun _ l => p.pivot b l)
  refine ⟨p.low,p.good.cat g,by simp,by rw [runCat,p.kill,g.zero],?_⟩
  intro vs m s l
  have h := p.hard _ (g.cat m) s l
  rw [←List.append_assoc] at h
  have e : run (ws++[u]++vs) (atom E a) s=0 := by
    unfold u; rw [runCat,kills,m.zero]
  have z := h.join (le_refl _) (le_refl _) (.inr rfl) e
  have := p.pos
  rw [show ws.length-1+1=(ws++[u]).length-1 by simp; omega] at z
  exact z

theorem topNice (e : Exponential E) (ν : List (R×R)) : Nice (topF E ν) := by
  induction ν with
  | nil => exact .const 0
  | cons i ν ih => exact ((Nice.const i.2).mul ((Nice.const i.1).mul ((atomPair e).sec _))).add ih

theorem runTop (e : Exponential E) (g : Good ws) (i : R×R) (ν : List (R×R)) :
    run ws (topF E (i::ν))=(fun s => i.2*(i.1*run ws (atom E i.1) s)+run ws (topF E ν) s) := by
  change run ws (fun s => i.2*(i.1*atom E i.1 s)+topF E ν s)=_
  have m := (atomPair e).sec i.1
  rw [g.add ((Nice.const i.2).mul ((Nice.const i.1).mul m)) (topNice e ν),
    g.scale ((Nice.const i.1).mul m),g.scale m]

theorem Sweep.bound (hc : CompleteUnit R) (b : Supply E μ) (p : Sweep E μ ws a false)
    (m : Valid ν) (ord : ν.Pairwise (fun i j => i.1<j.1)) (lo : ∀ i∈ν,a<i.1)
    (ne : ν≠[]) (hit : Hit (run ws (topF E ν)) xs) : xs.length < 2*ν.length := by
  induction ν generalizing a ws xs with
  | nil => exact False.elim (ne rfl)
  | cons i ν ih =>
    have k := lo i (by simp)
    have q := p.next b k
    obtain ⟨ys,j,y⟩ := reduce hc p.good (topNice b.exp _) hit (tailNice b.exp b.law.valid i.1)
      (fun _ h => p.nextNonzero b k h)
    by_cases l : ν=[]
    · subst ν
      rw [runTop b.exp q.good] at j
      have z := j.under (by
        intro s d
        have h := q.pivot b d
        have := m.head
        change i.2*(i.1*_) + run _ (fun _ => 0) s ≠ 0
        rw [q.good.zero]; dsimp only; have : i.1≠0 := by grind
        have : i.2≠0 := by grind
        grind)
      simp; omega
    obtain ⟨zs,w,j'⟩ := reduce hc q.good (topNice b.exp _) j ((atomPair b.exp).sec i.1)
      (fun _ h => q.pivot b h)
    have t := q.finish b
    rw [runTop b.exp t.good,kills] at w
    have g := List.pairwise_cons.mp ord
    have z := ih t m.tail g.2 g.1 l (w.shift (by intros; grind))
    simp; omega

theorem transformPos (e : Exponential E) (m : Law μ) (s : R) : 0<transformF E μ s :=
  m.positive (fun _ _ => e.pos _)

theorem heatLt (e : Exponential E) (l : 0<s) (d : 0<x) : heat E x s<1 := by
  have h := mul_pos d l
  unfold heat; exact lt_of_lt_of_le (e.strict (show -x*s<0 by grind)) (by rw [e.zero]; exact le_refl _)

theorem transformLt (e : Exponential E) (m : Law μ) (l : 0<s) : transformF E μ s<1 := by
  have z := m.positive (f:=fun x => 1-heat E x s) (by
    intro x d; have := heatLt e l d; grind)
  rw [mixSub,m.norm] at z
  unfold transformF; grind

theorem bottomPos (e : Exponential E) (m : Law μ) (l : 0<s) : 0<bottomF E μ s := by
  have := transformLt e m l
  have d : 0<1-transformF E μ s := by grind
  exact mul_pos (mul_pos (by grind) d) d

theorem count (hc : CompleteUnit R) (e : Exponential E) (m : Law μ)
    (h : Hit (wr (bottomF E μ) (topF E μ)) xs) : xs.length<2*μ.length := by
  have p : Sweep E μ [bottomF E μ] 0 false := by
    have n := tailNice e m.valid 0
    rw [tailZero e m] at n
    refine ⟨le_refl _,.single n (fun _ l => by have := bottomPos e m l; grind),by simp,?_,?_⟩
    · rw [tailZero e m]; exact kills [] _
    intros; exact ⟨[],rfl,by simp,by simp⟩
  exact p.bound hc (supply hc e m) m.valid m.ordered (fun _ i => (m.valid _ i).1) m.ne h

#print axioms count
end Switch.BM

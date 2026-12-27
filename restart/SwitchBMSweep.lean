import SwitchBMTail
import SwitchBMReduce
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

variable {vs : List (R → R)}

structure Supply (E : R → R) (μ : List (R×R)) : Prop where
  exp : Exponential E
  law : Law μ
  middle : ∀ ws, Good ws → ∀ s, 0<s → ∀ a b, 0≤a → a<b →
    run ws (tail E μ a) s=0 → run ws (tail E μ b) s=0 →
    ∃ x, a<x ∧ x<b ∧ run ws (atom E x) s=0
  last : ∀ ws, Good ws → ∀ s, 0<s → ∀ a, 0≤a →
    run ws (tail E μ a) s=0 → ∃ x, a<x ∧ run ws (atom E x) s=0

def Force (E : R → R) (ws : List (R → R)) (s a : R) (n : Nat) (strict : Bool) :=
  ∃ xs : List R, xs.length=n ∧ xs.Pairwise (· < ·) ∧
    ∀ x∈xs, run ws (atom E x) s=0 ∧ x≤a ∧ (strict=true → x<a)

theorem Force.le (e : Exponential E) (g : Good ws) (l : 0<s) {z : Bool}
    (v : Force E ws s a n z) : n≤ws.length := by
  obtain ⟨xs,r,o,m⟩ := v
  rw [←r]; exact limited e g l o (fun x h => (m _ h).1)

theorem Force.join {z : Bool} (v : Force E ws s a n z)
    (p : a≤x) (q : x≤b) (d : a<x ∨ z=true) (h : run ws (atom E x) s=0) :
    Force E ws s b (n+1) false := by
  obtain ⟨xs,r,o,m⟩ := v
  refine ⟨xs++[x],by simp [r],List.pairwise_append.mpr ⟨o,by simp,?_⟩,?_⟩
  · intro y k t e
    have := m y k
    have := List.mem_singleton.mp e
    grind
  intro y k
  rcases List.mem_append.mp k with j|j
  · have := m y j; grind
  have := List.mem_singleton.mp j; grind

structure Sweep (E : R → R) (μ : List (R×R)) (ws : List (R → R)) (a : R) (strict : Bool) : Prop where
  low : 0≤a
  good : Good ws
  pos : 0<ws.length
  kill : run ws (tail E μ a)=(fun _ => 0)
  hard : ∀ vs, Good vs → ∀ s, 0<s → Force E (ws++vs) s a (ws.length-1) strict

variable {z : Bool}

theorem Sweep.openEnd (b : Supply E μ) (p : Sweep E μ ws a z) (l : 0<s)
    (f : Force E ws s a ws.length false) : False := by
  obtain ⟨x,m,e⟩ := b.last ws p.good s l a p.low (congrFun p.kill s)
  have d := f.join (le_of_lt m) (le_refl _) (.inl m) e
  have := d.le b.exp p.good l; omega

theorem Sweep.pivot (b : Supply E μ) (p : Sweep E μ ws a true) (l : 0<s) :
    run ws (atom E a) s≠0 := by
  intro m
  have h := p.hard [] (by simp [Good]) s l
  rw [List.append_nil] at h
  have z := h.join (le_refl _) (le_refl _) (.inr rfl) m
  have := p.pos; rw [show ws.length-1+1=ws.length by omega] at z
  exact p.openEnd b l z

theorem Sweep.nextNonzero (b : Supply E μ) (p : Sweep E μ ws a false) (k : a<x)
    (l : 0<s) : run ws (tail E μ x) s≠0 := by
  intro m
  have h := p.hard [] (by simp [Good]) s l
  rw [List.append_nil] at h
  obtain ⟨r,u,v,j⟩ := b.middle ws p.good s l a x p.low k (congrFun p.kill s) m
  obtain ⟨t,d,e⟩ := b.last ws p.good s l x (le_trans p.low (le_of_lt k)) m
  have a0 := h.join (le_of_lt u) (le_of_lt v) (.inl u) j
  have b0 := a0.join (le_of_lt d) (le_refl _) (.inl d) e
  have := b0.le b.exp p.good l; omega

theorem Sweep.next (b : Supply E μ) (p : Sweep E μ ws a false) (k : a<x) :
    Sweep E μ (ws++[run ws (tail E μ x)]) x true := by
  let u := run ws (tail E μ x)
  have g : Good [u] := Good.single (p.good.preserves (tailNice b.exp b.law.valid _))
    (fun _ l => p.nextNonzero b k l)
  refine ⟨le_trans p.low (le_of_lt k),p.good.cat g,by simp, kills _ _,?_⟩
  intro vs m s l
  have h := p.hard _ (g.cat m) s l
  rw [←List.append_assoc] at h
  have j (t : R) (d : run (ws++[u]) (tail E μ t)=(fun _ => 0)) :
      run (ws++[u]++vs) (tail E μ t) s=0 := by
    rw [runCat,d,m.zero]
  obtain ⟨r,i,t,e⟩ := b.middle _ ((p.good.cat g).cat m) s l a x p.low k
    (j a (by rw [runCat,p.kill,g.zero])) (j x (kills ws _))
  obtain ⟨ys,n,o,z⟩ := h
  have := p.pos
  refine ⟨ys++[r],by simp [n]; omega,List.pairwise_append.mpr ⟨o,by simp,?_⟩,?_⟩
  · intro y w v q
    have := List.mem_singleton.mp q; have := z y w; grind
  intro y w
  change run (ws++[u]++vs) (atom E y) s=0 ∧ _
  rcases List.mem_append.mp w with w|w
  · have := z y w; grind
  have := List.mem_singleton.mp w; grind

#print axioms Sweep.next
end Switch.BM

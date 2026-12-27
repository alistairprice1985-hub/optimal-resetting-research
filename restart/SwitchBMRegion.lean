import SwitchBMValue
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

variable {d ε u₀ v₀ : R}
open Switch.Design
variable {j i : Row R} {L T H δ : R} {js ks : List (Row R)} {X Y : Nat → R}
variable {cs : List R}
variable {B : Board R} {I : Type}
namespace Board
variable {P : (Nat → R) → R}


structure Shift (X Y : Nat → R) (i : Row R) (r : R) : Prop where
  px : Cube X
  py : Cube Y
  incr : Y i.key≤X i.key
  nn : 0≤r
  apart : Apart i.key X Y r

def inc (i : Row R) (X Y : Nat → R) := X i.key-Y i.key

theorem Shift.all (g : Shift X Y i r) (ks : List (Row R)) :
    CloseAt X Y (r+inc i X Y) ks := by
  intro j _
  have := g.incr; have := g.nn
  unfold inc
  by_cases h : j.key=i.key
  · grind
  have := g.apart j.key h; grind

theorem Shift.pos (g : Shift X Y i r) : 0≤r+inc i X Y := by
  unfold inc; have := g.incr; have := g.nn; grind

theorem homeOrRow (B : Board R) (m : i∈B.js) (h : x<i.lo) :
    x≤B.T ∨ ∃ j∈B.js, Earlier j i ∧ j.lo≤x ∧ x≤j.hi := by
  by_cases j : x≤B.T
  · exact .inl j
  have := (B.plan.sound _ m).lt
  have := B.plan.high _ m
  obtain ⟨j,n,t,l⟩ := B.plan.cover x (by grind) (by grind)
  refine .inr ⟨j,n,?_,t,l⟩
  rcases orderedPair B.plan.ordered m n with v|v|v
  · grind
  · exact v
  unfold Earlier at v; grind

theorem leftBound (m : i∈B.js) (l : 0<x) (h : x<i.lo) (v : Near B z) (px : Cube X) :
    100*(B.value z x X-1) ≤ i.amp := by
  have w := B.plan.width _ m; have ep := B.ep
  rcases B.homeOrRow m h with k|⟨j,n,t,jl,ju⟩
  · have := (B.trackBase l k).close v px
    have u : B.baseline x≤1 := B.home.upper x l
    grind
  have q := (B.trackRow n jl ju).close v px
  have u := B.beamBound n jl
  have y := B.plan.sound _ n
  have := mul_le_mul_of_nonneg_right (limits y px).2 (le_of_lt u.1)
  have := mul_le_mul_of_nonneg_left u.2 (le_of_lt y.slope)
  have := mul_le_mul_of_nonneg_right y.size (le_of_lt ep)
  unfold Earlier at t; unfold inner at q; grind

def penalty (i : Row R) (X Y : Nat → R) (r : R) := i.amp*(r+inc i X Y)

theorem leftSlope (m : i∈B.js) (l : 0<x) (h : x<i.lo) (v : Near B z)
    (g : Shift X Y i r) :
    -penalty i X Y r≤10000*(B.value z x X-B.value z x Y) ∧
    10000*(B.value z x X-B.value z x Y)≤penalty i X Y r := by
  have d := mul_le_mul_of_nonneg_right (B.plan.width _ m) g.pos
  have := mul_nonneg (le_of_lt B.ep) g.pos
  unfold penalty
  rcases B.homeOrRow m h with k|⟨j,n,t,jl,ju⟩
  · have := (B.trackBase l k).slope v g.px g.py g.pos (g.all _)
    grind
  have q := (B.trackRow n jl ju).slope v g.px g.py g.pos (g.all _)
  have u := B.beamBound n jl
  have a := g.apart j.key (by have := t.1; omega)
  have y := (B.plan.sound _ n).slope
  have w := mul_pos y u.1
  have := mul_le_mul_of_nonneg_left a.1 (le_of_lt w)
  have := mul_le_mul_of_nonneg_left a.2 (le_of_lt w)
  have := mul_le_mul_of_nonneg_left (show B.beam x j≤2 by have := B.tinyE; grind)
    (mul_nonneg (le_of_lt y) g.nn)
  have := mul_le_mul_of_nonneg_right t.2.2.2 g.nn
  have := mul_nonneg (le_of_lt (B.plan.sound _ m).slope)
    (show 0≤inc i X Y by unfold inc; have := g.incr; grind)
  unfold inner knob at q
  grind

theorem rightBound (m : i∈B.js) (l : i.lo≤x) (h : x≤i.hi) (v : Near B z) (px : Cube X) :
    B.value z x X≤knob X i+5*B.ε := by
  have u := B.beamBound m l
  have a := span (B.plan.sound _ m) px
  have := mul_le_mul_of_nonneg_left u.2 (le_of_lt a.1)
  have := mul_le_mul_of_nonneg_right a.2 (le_of_lt B.ep)
  have q := (B.trackRow m l h).close v px
  unfold inner at q; grind

theorem edgeBound (m : i∈B.js) (v : Near B z) (px : Cube X) :
    B.value z i.lo X≤5*B.ε := by
  have p := B.plan.sound _ m
  have u := B.beamBound m (le_refl _)
  have a := span p px
  have k : B.beam i.lo i≤i.err := p.small _ p.low (.inl (le_refl _))
  have j := (B.extraSmall p.low)
  have f := B.offstage (x:=i.lo) p.low (ks:=B.js) (fun _ h => h) B.budget (by
    intro t d
    rcases orderedPair B.plan.ordered m d with r|r|r
    · rw [r]; exact .inl (le_refl _)
    · exact .inr r.2.2.1
    exact .inl (le_trans (le_of_lt p.lt) r.2.2.1))
  have := f.1 X px
  have q := (B.trackRow m (le_refl _) (le_of_lt p.lt)).le v.1 px
  have t : B.baseline i.lo≤B.ε := B.home.small _ p.low (.inr (B.plan.low _ m))
  unfold num at q
  have := B.ep; grind

#print axioms leftSlope
end Board
end Switch.BM

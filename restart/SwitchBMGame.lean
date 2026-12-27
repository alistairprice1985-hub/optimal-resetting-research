import SwitchBMRegion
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
variable {V : (Nat → R) → R → R → R}


def Pick (f : R → R) (l h x : R) := l≤x ∧ x≤h ∧ ∀ y,l≤y → y≤h → f y≤f x

structure Game (B : Board R) (V : (Nat → R) → R → R → R) : Prop where
  close : ∀ i∈B.js,∀ x,0<x → x≤B.H →
    ∃ z, Near B z ∧ ∀ X,Cube X → V X i.cost x=B.value z x X
  compact : ∀ i∈B.js,∀ X,Cube X → ∀ l h,0<l → l<h → ∃ x,Pick (V X i.cost) l h x

theorem rightSlope (m : i∈B.js) (l : i.lo≤x) (h : x≤i.hi) (v : Near B z)
    (g : Shift X Y i r) :
    (2*B.value z x Y≥1 → i.amp*inc i X Y-100*B.ε*(r+inc i X Y) ≤
      4*(B.value z x X-B.value z x Y)) ∧
    B.value z x X-B.value z x Y≤4*i.amp*inc i X Y+20*B.ε*(r+inc i X Y) := by
  have t := B.trackRow m l h
  have q := t.slope v g.px g.py g.pos (g.all _)
  have p := B.plan.sound _ m
  have u := B.beamBound m l
  have a := span p g.py
  have w := t.close v g.py
  have y := mul_nonneg (le_of_lt p.slope) (show 0≤inc i X Y by unfold inc; have := g.incr; grind)
  have d : B.inner x i X-B.inner x i Y=2*i.amp*inc i X Y*B.beam x i := by
    unfold inner knob inc; grind
  rw [d] at q
  have ep := B.tinyE
  constructor
  · intro j
    have := mul_le_mul_of_nonneg_right a.2 (le_of_lt u.1)
    unfold inner at w
    have := mul_le_mul_of_nonneg_left (show 1≤8*B.beam x i by grind) y
    have := mul_nonneg (le_of_lt B.ep) g.pos
    grind
  have := mul_le_mul_of_nonneg_left (show B.beam x i≤2 by grind) y
  grind

theorem Game.left (g : Game B V) (m : i∈B.js) (p : Cube X)
    (h : Pick (V X i.cost) B.L i.lo x) :
    x<i.lo ∧ 1-15*B.ε≤V X i.cost x ∧ 100*(V X i.cost x-1)≤i.amp := by
  obtain ⟨u,l,k,j⟩ := B.home.center
  have s := B.plan.sound _ m
  have z := B.plan.low _ m
  have t := B.plan.high _ m
  have h0 := h.2.2 u (le_of_lt l) (by grind)
  obtain ⟨a,v,w⟩ := g.close i m u (lt_trans B.home.low l) (by have := B.plan.le; grind)
  have d := (B.trackBase (lt_trans B.home.low l) (le_of_lt k)).close v p
  change B.baseline u=1 at j
  rw [w X p] at h0
  have l0 : 1-15*B.ε≤V X i.cost x := by grind
  have xp := lt_of_lt_of_le B.home.low h.1
  have op := s.lt
  obtain ⟨q,e,f⟩ := g.close i m x xp (by have := h.2.1; grind)
  have y : x<i.lo := by
    by_cases a : x=i.lo
    · subst x
      have := edgeBound m e p
      rw [f X p] at l0
      have := B.tinyE; grind
    have := h.2.1; grind
  exact ⟨y,l0,by rw [f X p]; exact leftBound m xp y e p⟩

theorem Game.right (g : Game B V) (m : i∈B.js) (p : Cube X)
    (h : Pick (V X i.cost) i.lo i.hi x) :
    i.lo<x ∧ knob X i-15*B.ε≤V X i.cost x ∧ V X i.cost x≤knob X i+5*B.ε ∧
      1≤2*V X i.cost x := by
  have s := B.plan.sound _ m
  obtain ⟨u,l,k,j⟩ := s.center
  have t := B.plan.high _ m
  have h0 := h.2.2 u (le_of_lt l) (le_of_lt k)
  obtain ⟨a,v,w⟩ := g.close i m u (lt_trans s.low l) (by grind)
  have d := (B.trackRow m (le_of_lt l) (le_of_lt k)).close v p
  have := mul_le_mul_of_nonneg_left j (le_of_lt (span s p).1)
  rw [w X p] at h0
  unfold inner beam at d
  have l0 : knob X i-15*B.ε≤V X i.cost x := by grind
  obtain ⟨q,e,f⟩ := g.close i m x (lt_of_lt_of_le s.low h.1) (le_trans h.2.1 t)
  have := B.tinyE
  have l1 : 1≤2*V X i.cost x := by have := s.size; have := limits s p; grind
  have y : i.lo<x := by
    by_cases a : x=i.lo
    · subst x
      have := edgeBound m e p
      rw [f X p] at l1
      grind
    have := h.1; grind
  exact ⟨y,l0,by rw [f X p]; exact rightBound m h.1 h.2.1 e p,l1⟩

#print axioms Game.right
end Board
end Switch.BM

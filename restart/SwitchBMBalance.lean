import SwitchBMGame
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


open Classical in
noncomputable def height (f : R → R) (l h : R) :=
  if v : ∃ x,Pick f l h x then f (Classical.choose v) else 0

theorem obtainHeight (w : ∃ x,Pick f a b x) : ∃ x,Pick f a b x ∧ f x=height f a b := by
  rw [height,dif_pos w]
  exact ⟨_,Classical.choose_spec w,rfl⟩

noncomputable def delta (B : Board R) (V : (Nat → R) → R → R → R)
    (i : Row R) (X : Nat → R) :=
  height (V X i.cost) i.lo i.hi-height (V X i.cost) B.L i.lo

theorem Game.heights (g : Game B V) (m : i∈B.js) (p : Cube X) :
    ∃ x y, Pick (V X i.cost) B.L i.lo x ∧ Pick (V X i.cost) i.lo i.hi y ∧
      B.delta V i X=V X i.cost y-V X i.cost x := by
  have q := B.plan.sound _ m
  obtain ⟨x,u,h⟩ := obtainHeight (g.compact i m X p B.L i.lo B.home.low
    (lt_of_lt_of_le B.home.lt (B.plan.low _ m)))
  obtain ⟨y,v,z⟩ := obtainHeight (g.compact i m X p i.lo i.hi q.low q.lt)
  exact ⟨x,y,u,v,by unfold delta; rw [h,z]⟩

theorem Game.deltaLeft (g : Game B V) (m : i∈B.js) (h : Shift X Y i r)
    (u : Pick (V X i.cost) B.L i.lo x) (v : Pick (V Y i.cost) B.L i.lo y) :
    10000*(V X i.cost x-V Y i.cost y)≤penalty i X Y r ∧
    -penalty i X Y r≤10000*(V X i.cost x-V Y i.cost y) := by
  have k := (g.left m h.px u).1
  have q := (g.left m h.py v).1
  have a := lt_of_lt_of_le B.home.low u.1
  have b := lt_of_lt_of_le B.home.low v.1
  have z := B.plan.high _ m
  have := (B.plan.sound _ m).lt
  obtain ⟨s,p,f⟩ := g.close _ m x a (by grind)
  obtain ⟨t,j,e⟩ := g.close _ m y b (by grind)
  have d := (leftSlope m a k p h).2
  have l := (leftSlope m b q j h).1
  rw [←f _ h.px,←f _ h.py] at d
  rw [←e _ h.px,←e _ h.py] at l
  have := u.2.2 y v.1 v.2.1; have := v.2.2 x u.1 u.2.1
  grind

theorem Game.deltaRight (g : Game B V) (m : i∈B.js) (h : Shift X Y i r)
    (u : Pick (V X i.cost) i.lo i.hi x) (v : Pick (V Y i.cost) i.lo i.hi y) :
    i.amp*inc i X Y-100*B.ε*(r+inc i X Y) ≤ 4*(V X i.cost x-V Y i.cost y) ∧
    V X i.cost x-V Y i.cost y≤4*i.amp*inc i X Y+20*B.ε*(r+inc i X Y) := by
  have z := B.plan.high _ m
  have a := (B.plan.sound _ m).low
  obtain ⟨s,p,f⟩ := g.close _ m x (lt_of_lt_of_le a u.1) (le_trans u.2.1 z)
  obtain ⟨t,j,e⟩ := g.close _ m y (lt_of_lt_of_le a v.1) (le_trans v.2.1 z)
  have d := (rightSlope m u.1 u.2.1 p h).2
  have l := (rightSlope m v.1 v.2.1 j h).1
  rw [←f _ h.px,←f _ h.py] at d
  rw [←e _ h.py,←e _ h.px] at l
  have := l (g.right m h.py v).2.2.2
  have := u.2.2 y v.1 v.2.1; have := v.2.2 x u.1 u.2.1
  grind

theorem Game.balanced (g : Game B V) (m : i∈B.js) :
    Balanced i.key (B.delta V i) (2*i.amp) := by
  have q := (B.plan.sound _ m).slope
  have d := B.plan.width _ m
  refine ⟨by grind,?_,?_,?_⟩
  · intro X p l
    obtain ⟨x,y,u,v,t⟩ := g.heights m p
    have := (g.left m p u).2.1
    have z := (g.right m p v).2.2.1
    unfold knob at z; rw [l] at z; have := B.ep; grind
  · intro X p l
    obtain ⟨x,y,u,v,t⟩ := g.heights m p
    have := (g.left m p u).2.2
    have z := (g.right m p v).2.1
    unfold knob at z; rw [l] at z; have := B.ep; grind
  intro X Y p k l r a w
  have h : Shift X Y i r := ⟨p,k,l,a,w⟩
  obtain ⟨x,y,u,v,t⟩ := g.heights m p
  obtain ⟨x',y',u',v',t'⟩ := g.heights m k
  have j := g.deltaLeft m h u u'
  have b := g.deltaRight m h v v'
  have e := mul_le_mul_of_nonneg_right d h.pos
  have := mul_nonneg (le_of_lt q) a
  have := mul_nonneg (le_of_lt q) (show 0≤X i.key-Y i.key by grind)
  unfold penalty inc at j
  unfold inc at b e
  constructor
  · grind
  intro z; subst r; grind

#print axioms Game.balanced
end Board
end Switch.BM

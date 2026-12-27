import SwitchBMBoard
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

def beam (B : Board R) (x : R) (i : Row R) := arm B.E B.b i.site x
def drift (B : Board R) (x : R) (i : Row R) := shadow B.E B.d i.site x
def baseline (B : Board R) (x : R) := arm B.E B.a 1 x
def num (B : Board R) (x : R) (X : Nat → R) := B.baseline x+series X B.js (B.beam x)
def extra (B : Board R) (x : R) (X : Nat → R) := series X B.js (B.drift x)
def value (B : Board R) (z x : R) (X : Nat → R) := B.num x X/(z*(1+B.extra x X))
def inner (B : Board R) (x : R) (i : Row R) (X : Nat → R) := knob X i*B.beam x i

theorem tinyE (B : Board R) : 100*B.ε≤1 := by have := B.ep; have := B.size; grind

theorem extraSmall (B : Board R) (l : 0<x) : Remainder (B.extra x) B.ε B.js := by
  apply sumControl B.plan.sound B.budget
  intro i m
  have p := B.plan.sound _ m
  exact ⟨le_of_lt (shadowBound B.p.exp B.p.dp p.near (le_of_lt p.far) l).1,p.bound x l⟩

theorem offstage (B : Board R) (l : 0<x) (m : ∀ i∈ks,i∈B.js)
    (t : total ks Row.err≤B.ε) (o : ∀ i∈ks,x≤i.lo ∨ i.hi≤x) :
    Remainder (fun X => series X ks (B.beam x)) B.ε ks := by
  apply sumControl (fun i h => B.plan.sound i (m i h)) t
  intro i h
  have p := B.plan.sound _ (m i h)
  exact ⟨le_of_lt (armPos B.p.exp B.p.bp p.near l),p.small x l (o i h)⟩

structure Track (B : Board R) (x : R) (P : (Nat → R) → R) : Prop where
  pos : 0<x
  bounds : ∀ X,Cube X → 0≤P X ∧ P X≤2 ∧ P X≤B.num x X ∧ B.num x X≤P X+3*B.ε
  change : ∀ X Y δ,0≤δ → CloseAt X Y δ B.js →
    -2*δ≤P X-P Y ∧ P X-P Y≤2*δ ∧
    -B.ε*δ≤B.num x X-B.num x Y-(P X-P Y) ∧ B.num x X-B.num x Y-(P X-P Y)≤B.ε*δ

theorem trackBase (B : Board R) (l : 0<x) (u : x≤B.T) :
    Track B x (fun _ => B.baseline x) := by
  have v := B.offstage l (ks:=B.js) (fun _ h => h) B.budget
    (fun _ m => .inl (le_trans u (B.plan.low _ m)))
  have ep := B.ep
  refine ⟨l,?_,?_⟩
  · intro X h
    have p : 0<B.baseline x := armPos B.p.exp B.p.ap (by grind) l
    have q : B.baseline x≤1 := B.home.upper x l
    have := v.1 X h
    unfold num; grind
  intro X Y δ g d
  have := v.2 X Y δ g d
  unfold num; grind

theorem beamBound (B : Board R) (m : i∈B.js) (l : i.lo≤x) :
    0<B.beam x i ∧ B.beam x i≤1+B.ε := by
  have p := B.plan.sound _ m
  have xp := lt_of_lt_of_le p.low l
  refine ⟨armPos B.p.exp B.p.bp p.near xp,?_⟩
  apply (mul_le_mul_iff_of_pos_right (shadePos B.p.exp xp)).mp
  exact le_trans (p.upper x xp) (B.home.late x (le_trans (B.plan.low _ m) l))

theorem trackRow (B : Board R) (m : i∈B.js) (l : i.lo≤x) (u : x≤i.hi) :
    Track B x (B.inner x i) := by
  have p := B.plan.sound _ m
  have xp := lt_of_lt_of_le p.low l
  obtain ⟨ks,h,a,r⟩ := B.pick m
  have v := B.offstage xp (fun j t => (a j t).1) r (by
    intro j t
    rcases (a j t).2 with d|d <;> unfold Earlier at d <;> grind)
  have eq (X : Nat → R) : B.num x X=B.baseline x+(B.inner x i X+series X ks (B.beam x)) := by
    rw [num,seriesPerm h]; rfl
  have g : 0<B.baseline x := armPos B.p.exp B.p.ap (by grind) xp
  have f : B.baseline x≤B.ε := B.home.small x xp (.inr (le_trans (B.plan.low _ m) l))
  have b := B.beamBound m l
  have z := B.tinyE
  have sz := p.size
  have y := mul_le_mul_of_nonneg_left (show B.beam x i≤1+B.ε from b.2) (le_of_lt p.slope)
  have t0 := mul_le_mul_of_nonneg_right sz (le_of_lt B.ep)
  refine ⟨xp,?_,?_⟩
  · intro X k
    have := mul_pos (span p k).1 b.1
    have := mul_le_mul_of_nonneg_right (limits p k).2 (le_of_lt b.1)
    have := v.1 X k
    rw [eq]; unfold inner; grind
  intro X Y δ w d
  have t := v.2 X Y δ w (fun j h => d _ (a j h).1)
  have j := d i m
  have e := mul_pos p.slope b.1
  have k := mul_le_mul_of_nonneg_left j.1 (le_of_lt e)
  have n := mul_le_mul_of_nonneg_left j.2 (le_of_lt e)
  have := mul_le_mul_of_nonneg_right (show i.amp*B.beam x i≤1 by grind) w
  rw [eq,eq]; unfold inner knob; grind

#print axioms trackRow
end Board
end Switch.BM

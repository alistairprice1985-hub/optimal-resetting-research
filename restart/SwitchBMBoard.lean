import SwitchBMPlan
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

structure Board (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  E : R → R
  a : R
  b : R
  d : R
  u : R
  v : R
  ε : R
  L : R
  T : R
  H : R
  js : List (Row R)
  p : Profile E a b d u v
  ep : 0<ε
  size : 1000000*ε≤1
  home : Home E a ε L T
  plan : Plan E b d ε T H js
  budget : total js Row.err≤ε

theorem separate (o : js.Pairwise (fun j i => Earlier i j)) (h : j∈js) :
    ∃ ks, js.Perm (j::ks) ∧ ∀ i∈ks, Earlier i j ∨ Earlier j i := by
  induction js with
  | nil => simp at h
  | cons k js ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨js,.refl _,fun _ m => .inl (a _ m)⟩
    obtain ⟨ks,p,l⟩ := ih b h
    refine ⟨k::ks,(List.Perm.cons _ p).trans (.swap _ _ _),?_⟩
    have aj := a j h
    intro i m; rcases List.mem_cons.mp m with rfl|m
    · exact .inr aj
    exact l _ m

theorem orderedPair (o : js.Pairwise (fun j i => Earlier i j)) (h : j∈js) (g : i∈js) :
    i=j ∨ Earlier i j ∨ Earlier j i := by
  obtain ⟨ks,p,l⟩ := separate o h
  exact (List.mem_cons.mp (p.mem_iff.mp g)).imp_right (l i)

theorem Board.pick (B : Board R) (m : j∈B.js) :
    ∃ ks, B.js.Perm (j::ks) ∧ (∀ i∈ks,i∈B.js ∧ (Earlier i j ∨ Earlier j i)) ∧
      total ks Row.err≤B.ε := by
  obtain ⟨ks,p,h⟩ := separate B.plan.ordered m
  have a := B.budget
  rw [perm p,total] at a
  have := (B.plan.sound _ m).budget
  exact ⟨ks,p,fun i l => ⟨p.mem_iff.mpr (by simp [l]),h i l⟩,by grind⟩

def knob (X : Nat → R) (i : Row R) := 1+i.amp*(2*X i.key-1)

theorem limits (w : Sound E b d i) (h : Cube X) :
    1-i.amp≤knob X i ∧ knob X i≤1+i.amp := by
  have := mul_nonneg (le_of_lt w.slope) (h i.key).1
  have := mul_le_mul_of_nonneg_left (h i.key).2 (le_of_lt w.slope)
  unfold knob; grind

theorem span (w : Sound E b d i) (h : Cube X) : 0<knob X i ∧ knob X i≤2 := by
  have := limits w h; have := w.size; grind

def CloseAt (X Y : Nat → R) (δ : R) (js : List (Row R)) :=
  ∀ i∈js,-δ≤X i.key-Y i.key ∧ X i.key-Y i.key≤δ

def series (X : Nat → R) (js : List (Row R)) (g : Row R → R) :=
  total js (fun i => knob X i*g i)

theorem seriesPerm {g : Row R → R} (p : js.Perm (j::ks)) (X : Nat → R) :
    series X js g=knob X j*g j+series X ks g := perm p _

def Remainder (P : (Nat → R) → R) (ε : R) (js : List (Row R)) :=
  (∀ X,Cube X → 0≤P X ∧ P X≤2*ε) ∧
    ∀ X Y δ,0≤δ → CloseAt X Y δ js → -ε*δ≤P X-P Y ∧ P X-P Y≤ε*δ

theorem sumControl {g : Row R → R} (m : ∀ i∈js,Sound E b d i)
    (t : total js Row.err≤ε) (p : ∀ i∈js,0≤g i ∧ g i≤i.err) :
    Remainder (fun X => series X js g) ε js := by
  induction js generalizing ε with
  | nil =>
    change (0:R)≤ε at t
    refine ⟨fun _ _ => ?_,?_⟩
    · simp only [series,total]; grind
    intro X Y δ l _
    simp only [series,total]; have := mul_nonneg t l; grind
  | cons i js ih =>
    rw [total] at t
    have z := m i (by simp)
    have o := p i (by simp)
    have l := ih (fun _ h => m _ (by simp [h])) (show total js Row.err≤ε-i.err by grind)
      (fun _ h => p _ (by simp [h]))
    constructor
    · intro X h
      have u := span z h
      have := mul_nonneg (le_of_lt u.1) o.1
      have := mul_le_mul_of_nonneg_right u.2 o.1
      have := l.1 X h
      change 0≤knob X i*g i+series X js g ∧ knob X i*g i+series X js g≤_
      grind
    intro X Y δ f r
    have j := l.2 X Y δ f (fun _ h => r _ (by simp [h]))
    have k := r i (by simp)
    have a := mul_le_mul_of_nonneg_right z.size f
    have u := mul_le_mul_of_nonneg_left k.1 (le_of_lt z.slope)
    have v := mul_le_mul_of_nonneg_left k.2 (le_of_lt z.slope)
    have w : -δ≤knob X i-knob Y i ∧ knob X i-knob Y i≤δ := by unfold knob; grind
    have := mul_le_mul_of_nonneg_right w.1 o.1
    have := mul_le_mul_of_nonneg_right w.2 o.1
    have := mul_le_mul_of_nonneg_right o.2 f
    change _≤knob X i*g i+series X js g-(knob Y i*g i+series Y js g) ∧
      knob X i*g i+series X js g-(knob Y i*g i+series Y js g)≤_
    grind

#print axioms sumControl
end Switch.BM

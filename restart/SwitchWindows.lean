import SwitchBumps
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}

variable {V : (Nat → R) → R → R → R} {W : (Nat → R) → R → R}

def MaxOn (f : R → R) (T : R → Prop) (x : R) :=
  0≤x ∧ T x ∧ ∀ y, 0≤y → T y → f y ≤ f x

def Compact (W : (Nat → R) → R → R) :=
  ∀ X, Cube X → ∀ a b, 0≤a → a<b → ∃ x, a≤x ∧ x≤b ∧
    ∀ y, a≤y → y≤b → W X y≤W X x

structure Bounds (W : (Nat → R) → R → R) (T : R → Prop) (j : Site R) : Prop where
  cold : ∀ X, Cube X → X j.id=0 → ∀ x, 0≤x → Window j x → W X x ≤ W X 0
  hot : ∀ X, Cube X → X j.id=1 → ∀ y, 0≤y → y≤j.cut → W X y ≤ W X j.a
  outside : ∀ X, Cube X → ∀ x, j.cut < x → T x → ¬Window j x → W X x ≤ W X 0
  slopes : ∀ X Y, Cube X → Cube Y → Y j.id≤X j.id → ∀ h, 0≤h → Apart j.id X Y h →
    ∀ x y, 0≤x → Window j x → 0≤y → y≤j.cut →
    let g := (W X x-W X y)-(W Y x-W Y y)
    j.mass*(4*(X j.id-Y j.id)-h) ≤ 1000*g ∧ (h=0 → g ≤ 4*j.mass*(X j.id-Y j.id))

def Equal (j : Site R) (f : R → R) :=
  ∃ x y, MaxOn f (Window j) x ∧ MaxOn f (fun r => r≤j.cut) y ∧ f x=f y

theorem windows (v : Valid j) (dp : 0<j.cut) (a : Compact W) (b : Bounds W T j) :
    ∃ F, Balanced j.id F j.mass ∧ ∀ X, Cube X → F X=0 → Equal j (W X) := by
  classical
  have wins (X : Nat → R) (u : Cube X) :
      ∃ x y, MaxOn (W X) (Window j) x ∧ MaxOn (W X) (fun r => r≤j.cut) y := by
    let d := j.a/4
    have de : d*4=j.a := denom (by grind)
    have ap := v.ap
    obtain ⟨x,l,z,p⟩ := a X u d (4*j.a) (by grind) (by grind)
    obtain ⟨y,w,k,s⟩ := a X u 0 j.cut (le_refl _) dp
    refine ⟨x,y,⟨by grind,⟨by grind,z⟩,?_⟩,w,k,s⟩
    intro r _ h
    exact p r (by have := h.1; grind) h.2
  let F := fun X => if h : Cube X then
    W X (Classical.choose (wins X h))-W X (Classical.choose (Classical.choose_spec (wins X h))) else 0
  have val (X : Nat → R) (u : Cube X) : ∃ x y, MaxOn (W X) (Window j) x ∧
      MaxOn (W X) (fun r => r≤j.cut) y ∧ F X=W X x-W X y := by
    let k := Classical.choose_spec (wins X u)
    have z := Classical.choose_spec k
    exact ⟨_,_,z.1,z.2,by simp only [F,dif_pos u]⟩
  have ap := v.ap
  refine ⟨F,⟨v.mp,?_,?_,?_⟩,?_⟩
  · intro X u d
    obtain ⟨x,y,l,r,w⟩ := val X u
    have := b.cold X u d x l.1 l.2.1
    have := r.2.2 0 (le_refl _) (le_of_lt dp)
    grind
  · intro X u d
    obtain ⟨x,y,l,r,w⟩ := val X u
    have := b.hot X u d y r.1 r.2.1
    have := l.2.2 j.a (le_of_lt ap) ⟨by grind,by grind⟩
    grind
  · intro X Y u t e h hp near
    obtain ⟨x,y,l,r,w⟩ := val X u
    obtain ⟨z,m,q,s,j'⟩ := val Y t
    have k := b.slopes X Y u t e h hp near
    have l1 := l.2.2 z q.1 q.2.1
    have r1 := r.2.2 m s.1 s.2.1
    have q1 := q.2.2 x l.1 l.2.1
    have s1 := s.2.2 y r.1 r.2.1
    constructor
    · have := (k z y q.1 q.2.1 r.1 r.2.1).1; grind
    intro eq
    have := (k x m l.1 l.2.1 s.1 s.2.1).2 eq
    grind
  intro X u z
  obtain ⟨x,y,l,r,w⟩ := val X u
  exact ⟨x,y,l,r,by grind⟩

theorem simultaneous (hc : CompleteUnit R) (nd : (ids xs).Nodup)
    (p : ∀ j∈xs, ∃ f, Balanced j.id f j.mass ∧ ∀ X, Cube X → f X=0 →
      Equal j (V X j.c)) : ∃ X, Cube X ∧ ∀ j∈xs, Equal j (V X j.c) := by
  classical
  have z : ∃ f : Nat → (Nat → R) → R, ∀ j∈xs, Balanced j.id (f j.id) j.mass ∧
      ∀ X, Cube X → f j.id X=0 → Equal j (V X j.c) := by
    induction xs with
    | nil => exact ⟨fun _ _ => 0,by simp⟩
    | cons j xs ih =>
      obtain ⟨no,v⟩ := List.nodup_cons.mp nd
      obtain ⟨f,u⟩ := ih v (fun _ h => p _ (by simp [h]))
      obtain ⟨g,h⟩ := p j (by simp)
      refine ⟨fun i => if i=j.id then g else f i,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|w
      · simp only [if_true]; exact h
      have ne : k.id≠j.id := fun e => no (List.mem_map.mpr ⟨k,w,e⟩)
      simp only [if_neg ne]; exact u k w
  obtain ⟨f,w⟩ := z
  obtain ⟨X,u,d⟩ := matchAll hc (ids xs) f (by
    intro i hi
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp hi
    exact ⟨_,(w j h).1⟩)
  exact ⟨X,u,fun j h => (w j h).2 X u (d _ (List.mem_map.mpr ⟨j,h,rfl⟩))⟩

#print axioms simultaneous
end Switch.Design

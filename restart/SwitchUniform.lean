import SwitchBounded
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}


theorem Reg.replace (p : Reg F) (e : Eventually (fun t => ∀ X, Cube X → ∀ r, 0≤r →
    F t X r=G t X r)) : Reg G := by
  obtain ⟨k,l,h⟩ := p
  refine ⟨k,l,(h.and e).map ?_⟩
  rintro t _ ⟨u,v⟩
  constructor
  · intro X p r b; rw [←v _ p _ b]; exact u.value _ p _ b
  intro X Y p q h a c r b
  rw [←v _ p _ b,←v _ q _ b]
  exact u.lip _ _ p q h a c _ b

theorem Reg.sample (p : Reg F) (r : R) (l : 0≤r) :
    Reg (fun t X _ => F t X r) := by
  obtain ⟨k,b,h⟩ := p
  refine ⟨k,b,h.map ?_⟩
  intro t _ u
  exact ⟨fun X p _ _ => u.value _ p r l, fun X Y p q h a c _ _ => u.lip _ _ p q h a c r l⟩

theorem Reg.scalar (f : R → R) (p : 0<K) (e : ∀ r, 0≤r → Box K (f r)) :
    Reg (fun _ _ r => f r) := by
  refine ⟨K,p,.all ?_⟩
  intro t _
  refine ⟨fun _ _ r l => e r l,?_⟩
  intro X Y _ _ h a _ r _
  have := mul_nonneg (le_of_lt p) a; unfold Box; grind

theorem Reg.tiny (p : Reg F) (d : 0<δ) :
    Eventually (BoundsAt (fun t X r => t*F t X r) δ) := by
  obtain ⟨k,l,h⟩ := p
  apply (h.and (.tiny k d)).map
  rintro t b ⟨u,v⟩
  have a : Box t t := by unfold Box; grind
  refine ⟨fun X p r l => (a.mul (u.value X p r l)).grow (le_of_lt v),?_⟩
  intro X Y p q h l c r g
  have := a.mul (u.lip X Y p q h l c r g)
  have := mul_le_mul_of_nonneg_right (le_of_lt v) l
  unfold Box at *; grind

theorem invBox (l : 1≤2*x) : Box 2 ((1:R)/x) := by
  have a : 0<x := by grind
  have e : 1/x*x=(1:R) := denom a
  unfold Box
  constructor <;> apply (mul_le_mul_iff_of_pos_right a).mp <;> grind

theorem Reg.inv (p : Reg F) (l : Eventually (fun t => ∀ X, Cube X → ∀ r, 0≤r → 1≤2*F t X r)) :
    Reg (fun t X r => 1/F t X r) := by
  obtain ⟨k,b,u⟩ := p
  refine ⟨2+4*k,by grind,(u.and l).map ?_⟩
  rintro t _ ⟨a,c⟩
  refine ⟨fun X p r l => (invBox (c X p r l)).grow (by grind),?_⟩
  intro X Y p q h l n r g
  have xp := c X p r g; have yp := c Y q r g
  have x : 1/F t X r*F t X r=1 := denom (by grind)
  have y : 1/F t Y r*F t Y r=1 := denom (by grind)
  have e : (1/F t X r)-(1/F t Y r)=
      (1/F t X r)*(1/F t Y r)*(F t Y r-F t X r) := by
    have := congrArg (·*(1/F t Y r)) x
    have := congrArg (·*(1/F t X r)) y
    grind
  rw [e]
  exact (((invBox xp).mul (invBox yp)).mul (a.lip Y X q p h l n.symm r g)).grow (by grind)

theorem Reg.one (p : Reg F) :
    Eventually (fun t => ∀ X, Cube X → ∀ r, 0≤r → 1≤2*(1+t*F t X r)) := by
  have d : (1:R)/2*2=1 := denom (by grind)
  apply (p.tiny (show 0<(1:R)/2 by grind)).map
  intro t _ a X b r l
  have := a.value X b r l
  unfold Box at this; grind

theorem Reg.normal (p : Reg F) : Reg (fun t X r => 1/(1+t*F t X r)) :=
  ((Reg.fixed 1).add (Reg.rate.mul p)).inv p.one

theorem Reg.total {I : Type} (xs : List I) (f : I → FieldFn R)
    (a : ∀ i∈xs, Reg (f i)) :
    Reg (fun t X r => FirstStep.total xs (fun i => f i t X r)) := by
  induction xs with
  | nil => exact .fixed 0
  | cons i xs ih =>
    exact (a i (by simp)).add (ih (fun _ m => a _ (by simp [m])))

#print axioms Reg.normal
end Path
end Switch.Design

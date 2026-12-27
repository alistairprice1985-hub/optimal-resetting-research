import SwitchInverse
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
abbrev FieldFn (R : Type) := R → (Nat → R) → R → R
variable {F G J U W : FieldFn R}


def Box (K : R) (x : R) := -K ≤ x ∧ x ≤ K

theorem Box.add (u : Box K x) (v : Box L y) : Box (K+L) (x+y) := by
  unfold Box at *; grind

theorem Box.sub (u : Box K x) (v : Box L y) : Box (K+L) (x-y) := by
  unfold Box at *; grind

theorem Box.grow (u : Box K x) (a : K≤L) : Box L x := by
  unfold Box at *; grind

theorem Box.mul (a : Box K x) (b : Box L y) : Box (K*L) (x*y) := by
  unfold Box at *
  have l : 0≤L := by grind
  have := mul_le_mul_of_nonneg_right a.1 l
  have := mul_le_mul_of_nonneg_right a.2 l
  by_cases h : 0≤x
  · have := mul_le_mul_of_nonneg_left b.1 h
    have := mul_le_mul_of_nonneg_left b.2 h
    grind
  have := mul_le_mul_of_nonneg_left b.1 (show 0≤-x by grind)
  have := mul_le_mul_of_nonneg_left b.2 (show 0≤-x by grind)
  grind

theorem Box.nonneg (u : Box K x) : 0≤K := by unfold Box at u; grind

theorem boxOf (x : R) : ∃ K, 0<K ∧ Box K x := by
  by_cases h : 0≤x
  · exact ⟨x+1,by grind,by unfold Box; grind⟩
  exact ⟨1-x,by grind,by unfold Box; grind⟩

def Eventually (P : R → Prop) := ∃ δ, 0<δ ∧ ∀ t, 0<t → t<δ → P t

variable {P Q : R → Prop}

theorem Eventually.all (p : ∀ t, 0<t → P t) : Eventually P :=
  ⟨1,by grind,fun t h _ => p t h⟩

theorem Eventually.small (a : 0<δ) : Eventually (fun t => t<δ) :=
  ⟨δ,a,fun _ _ l => l⟩

theorem Eventually.map (p : Eventually P) (f : ∀ t, 0<t → P t → Q t) : Eventually Q := by
  obtain ⟨d,l,v⟩ := p
  exact ⟨d,l,fun t a b => f t a (v t a b)⟩

theorem Eventually.and (p : Eventually P) (q : Eventually Q) :
    Eventually (fun t => P t ∧ Q t) := by
  obtain ⟨d,l,v⟩ := p
  obtain ⟨e,m,w⟩ := q
  obtain ⟨u,b,h,j⟩ := smaller l m
  exact ⟨u,b,fun t a r => ⟨v t a (lt_trans r h),w t a (lt_trans r j)⟩⟩

theorem Eventually.forallList {I : Type} (xs : List I) {p : I → R → Prop}
    (q : ∀ x∈xs, Eventually (p x)) : Eventually (fun t => ∀ x∈xs, p x t) := by
  induction xs with
  | nil => exact .all (by simp)
  | cons i xs ih =>
    apply ((q i (by simp)).and (ih (fun j m => q _ (by simp [m])))).map
    intro t _ e j m
    rcases List.mem_cons.mp m with rfl|l
    · exact e.1
    exact e.2 j l

theorem Eventually.tiny (x : R) (p : 0<δ) : Eventually (fun t => t*x<δ) := by
  obtain ⟨a,b,e⟩ := Fixed.tiny x p
  refine ⟨a,b,?_⟩
  intro t l h
  by_cases q : 0<x
  · exact lt_trans (mul_lt_mul_of_pos_right h q) e
  have := mul_nonneg (le_of_lt l) (show 0≤-x by grind); grind

structure BoundsAt (F : FieldFn R) (K t : R) : Prop where
  value : ∀ X, Cube X → ∀ r, 0≤r → Box K (F t X r)
  lip : ∀ X Y, Cube X → Cube Y → ∀ h, 0≤h → Close X Y h →
    ∀ r, 0≤r → Box (K*h) (F t X r-F t Y r)

def Reg (F : FieldFn R) := ∃ K, 0<K ∧ Eventually (BoundsAt F K)

theorem Reg.fixed (a : R) : Reg (fun _ _ _ => a) := by
  obtain ⟨d,l,u⟩ := boxOf a
  refine ⟨_,l,.all ?_⟩
  intro t _
  exact ⟨by intros; exact u,fun _ _ _ _ _ a _ _ _ => by
    have := mul_nonneg (le_of_lt l) a; unfold Box; grind⟩

theorem Reg.rate : Reg (R:=R) (fun t _ _ => t) := by
  refine ⟨1,by grind,(Eventually.small (show (0:R)<1 by grind)).map ?_⟩
  intro t a b
  exact ⟨by intros; unfold Box; grind,by intros; unfold Box; grind⟩

theorem Reg.coord (i : Nat) : Reg (R:=R) (fun _ X _ => X i) := by
  refine ⟨1,by grind,.all ?_⟩
  intro t _
  refine ⟨fun X p _ _ => ?_,fun X Y _ _ _ _ a _ _ => ?_⟩
  · have := p i; unfold Box; grind
  have := a i; unfold Box; grind

theorem Reg.add (a : Reg F) (b : Reg G) : Reg (fun t X r => F t X r+G t X r) := by
  obtain ⟨k,l,p⟩ := a
  obtain ⟨m,h,q⟩ := b
  refine ⟨k+m,by grind,(p.and q).map ?_⟩
  rintro t _ ⟨u,v⟩
  refine ⟨fun X a r g => (u.value X a r g).add (v.value X a r g),?_⟩
  intro X Y a b h l n r g
  have := (u.lip X Y a b h l n r g).add (v.lip X Y a b h l n r g)
  unfold Box at *; grind

theorem Reg.mul (a : Reg F) (b : Reg G) : Reg (fun t X r => F t X r*G t X r) := by
  obtain ⟨k,l,p⟩ := a
  obtain ⟨m,h,q⟩ := b
  have := mul_pos l h
  refine ⟨2*k*m,by grind,(p.and q).map ?_⟩
  rintro t _ ⟨u,v⟩
  refine ⟨fun X a r g => ((u.value X a r g).mul (v.value X a r g)).grow (by grind),?_⟩
  intro X Y a b h l n r g
  have := ((u.lip X Y a b h l n r g).mul (v.value X a r g)).add
    ((u.value Y b r g).mul (v.lip X Y a b h l n r g))
  unfold Box at *; grind

theorem Reg.sub (a : Reg F) (b : Reg G) : Reg (fun t X r => F t X r-G t X r) := by
  have := a.add ((Reg.fixed (-1)).mul b)
  rw [show (fun t X r => F t X r-G t X r)=(fun t X r => F t X r+ -1*G t X r) by funext; grind]
  exact this

#print axioms Reg.mul
end Path
end Switch.Design

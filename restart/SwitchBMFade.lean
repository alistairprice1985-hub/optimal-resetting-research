import SwitchBMKernel
import SwitchBMCross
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


theorem large (a b : R) : ∃ c, a<c ∧ b<c := by
  by_cases h : a≤b
  · exact ⟨b+1,by grind⟩
  exact ⟨a+1,by grind⟩

theorem Fades.equalAfter (m : Fades f) (a : R) (h : ∀ x, a<x → g x=f x) :
    Fades g := by
  intro d l
  obtain ⟨b,v⟩ := m d l
  obtain ⟨c,p,q⟩ := large a b
  exact ⟨c,fun x r => by rw [h x (by grind)]; exact v x (by grind)⟩

theorem Fades.zero : Fades (R:=R) (fun _ => 0) :=
  fun _ _ => ⟨0,by intros; grind⟩

theorem Fades.sub (p : Fades f) (q : Fades g) : Fades (fun x => f x-g x) := by
  intro d l
  obtain ⟨δ,h,k⟩ := Fixed.tiny 2 l
  obtain ⟨a,u⟩ := p δ h
  obtain ⟨b,v⟩ := q δ h
  obtain ⟨c,r,s⟩ := large a b
  refine ⟨c,?_⟩
  intro x l
  have := u x (by grind); have := v x (by grind)
  grind

theorem Fades.add (p : Fades f) (q : Fades g) : Fades (fun x => f x+g x) :=
  (p.sub (Fades.zero.sub q)).equalAfter 0 (by intros; grind)

theorem Fades.times (p : Fades f) (_h : 0<a) (b : R)
    (u : ∀ x, b<x → -a≤g x ∧ g x≤a) : Fades (fun x => g x*f x) := by
  intro d l
  obtain ⟨δ,h,k⟩ := Fixed.tiny a l
  obtain ⟨t,v⟩ := p δ h
  obtain ⟨w,r,s⟩ := large b t
  refine ⟨w,?_⟩
  intro x l
  have j := v x (by grind)
  have f0 : Design.Path.Box δ (f x) := by unfold Design.Path.Box; grind
  have a0 : Design.Path.Box a (g x) := u x (by grind)
  have := a0.mul f0
  unfold Design.Path.Box at *; grind

theorem Fades.scale (p : Fades f) (a : R) : Fades (fun x => a*f x) := by
  obtain ⟨k,l,m⟩ := Design.Path.boxOf a
  exact p.times l 0 (fun _ _ => m)

theorem boundHeat (e : Exponential E) (l : 0<s) (m : 0<x) :
    0<x*heat E x s ∧ x*heat E x s<s⁻¹ := by
  have b := e.inverse (x*s)
  have u := mul_lt_mul_of_pos_right (show x*s<E (x*s) by have := e.lower (x*s); grind)
    (e.pos (-(x*s)))
  unfold heat; rw [show -x*s= -(x*s) by grind]
  refine ⟨mul_pos m (e.pos _),?_⟩
  apply (mul_lt_mul_iff_of_pos_right l).mp
  have := Field.inv_mul_cancel (a:=s) (by grind); grind

theorem heatFade (e : Exponential E) (l : 0<s) :
    Fades (fun x => heat E x s) := by
  intro d p
  refine ⟨s⁻¹/d,?_⟩
  intro x m
  have eq : s⁻¹/d*d=s⁻¹ := denom p
  have v := mul_lt_mul_of_pos_right m p
  have := inv_pos_iff.mpr l
  have b : 0<x := by apply (mul_lt_mul_iff_of_pos_right p).mp; grind
  have := boundHeat e l b
  constructor <;> apply (mul_lt_mul_iff_of_pos_left b).mp <;> grind

theorem Horner.fade (v : R) (e : Exponential E) (h : Horner n F f) (l : 0<s) :
    Fades (fun x => F x v*heat E x s) := by
  induction h generalizing s with
  | nil a => exact (heatFade e l).scale _
  | @step n G f g a b ih =>
    obtain ⟨t,k,u⟩ := between l
    have p : 0<s-t := by grind
    have b0 := (ih k).times (g:=fun x => x*heat E x (s-t)) (inv_pos_iff.mpr p) 0
      (fun x m => by have := boundHeat e p m; grind)
    apply (((heatFade e l).scale (g v)).add b0).equalAfter 0
    intro x _
    have h : heat E x s=heat E x t*heat E x (s-t) := by
      unfold heat; rw [←e.add,show -x*t+ -x*(s-t)= -x*s by grind]
    rw [h]; grind

theorem opFade (e : Exponential E) (h : Good ws) (v : Nice u)
    (nz : ∀ t, 0<t → u t≠0) (l : 0<s) :
    Fades (fun x => run ws (fun t => u t*heat E x t) s) := by
  obtain ⟨F,g,p,q,m⟩ := operator e h (.nil v) nz
  apply (p.fade s e l).equalAfter 0
  intro x _
  exact congrFun (m x) s

#print axioms opFade
end Switch.BM

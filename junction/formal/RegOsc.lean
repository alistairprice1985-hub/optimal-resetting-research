import VolBVProfile
import GreenResponse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}

/-- The oscillation across a subinterval is bounded by an arbitrarily
small tolerance plus the increase of a monotone function. -/
structure Modulus (L e : R) (f F : R → R) : Prop where
  inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → F a ≤ F b
  diff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
    -(F b-F a+e) ≤ f b-f a ∧ f b-f a ≤ F b-F a+e

def Reg (L : R) (f : R → R) := ∀ e : R, 0 < e → ∃ F, Modulus L e f F

theorem ofBV (p : BV L f) : Reg L f := by
  obtain ⟨F,h⟩ := p
  intro e he
  refine ⟨F,fun _ _ a b c => h.inc a b c,?_⟩
  intro x y a b c
  have := h x y a b c
  grind

theorem fixed (x : R) (L : R) : BV L (fun _ => x) :=
  BV.mono (fun _ _ _ _ _ => le_refl _)

theorem plusBV (p : BV L f) (q : BV L g) : BV L (fun x => f x + g x) := by
  obtain ⟨F,h⟩ := p
  obtain ⟨G,k⟩ := q
  refine ⟨fun t => F t+G t,?_⟩
  intro x y l u z
  have := h x y l u z
  have := k x y l u z
  grind

theorem scaleBV (t : R) (p : BV L f) : BV L (fun x => t*f x) := (fixed t L).mul p

theorem subBV (p : BV L f) (q : BV L g) : BV L (fun x => f x - g x) := by
  rw [show (fun x => f x-g x)=(fun x => f x+(-1)*g x) by funext x; grind]
  exact plusBV p (scaleBV _ q)

theorem Reg.bound (p : Reg L f) :
    ∃ K, 0 < K ∧ ∀ x, Inside L x → -K ≤ f x ∧ f x ≤ K := by
  obtain ⟨F,q⟩ := p 1 zero_lt_one
  have := sq_nonneg (a:=f 0)
  have := sq_nonneg (a:=f 0+1)
  have := sq_nonneg (a:=f 0-1)
  have := sq_nonneg (a:=F L-F 0)
  have := sq_nonneg (a:=F L-F 0-1)
  refine ⟨3+(f 0)^2+(F L-F 0)^2,by grind,?_⟩
  intro x hx
  have := q.diff 0 x (le_refl _) hx.1 hx.2
  have := q.inc x L hx.1 hx.2 (le_refl _)
  grind

theorem splitTol (he : 0 < e) (ha : 0 < a) : ∃ t, 0 < t ∧ a*t=e := by
  have ht := Field.mul_inv_cancel (a:=a) (by grind)
  refine ⟨a⁻¹*e,mul_pos (inv_pos_iff.mpr ha) he,?_⟩
  rw [←Semiring.mul_assoc,ht,Semiring.one_mul]

theorem Reg.mul (p : Reg L f) (q : Reg L g) : Reg L (wt f g) := by
  obtain ⟨K,k,hk⟩ := p.bound
  obtain ⟨M,m,hm⟩ := q.bound
  intro e he
  obtain ⟨t,ht,te⟩ := splitTol he (show 0 < K+M by grind)
  obtain ⟨F,u⟩ := p t ht
  obtain ⟨G,v⟩ := q t ht
  refine ⟨fun x => K*G x+M*F x,?_,?_⟩
  · intro a b l h z
    have := mul_le_mul_of_nonneg_left (u.inc a b l h z) (le_of_lt m)
    have := mul_le_mul_of_nonneg_left (v.inc a b l h z) (le_of_lt k)
    grind
  intro a b l h z
  have := sand (hk a ⟨l,le_trans h z⟩) (v.diff a b l h z)
  have := sand (hm b ⟨le_trans l h,z⟩) (u.diff a b l h z)
  unfold wt
  grind

theorem Reg.add (p : Reg L f) (q : Reg L g) : Reg L (fun x => f x+g x) := by
  intro e he
  obtain ⟨t,ht,te⟩ := splitTol he (show (0:R) < 2 by grind)
  obtain ⟨F,u⟩ := p t ht
  obtain ⟨G,v⟩ := q t ht
  refine ⟨fun x => F x+G x,?_,?_⟩
  · intro a b l h z
    have := u.inc a b l h z
    have := v.inc a b l h z
    grind
  intro a b l h z
  have := v.diff a b l h z
  have := u.diff a b l h z
  grind

theorem Reg.scale (t : R) (p : Reg L f) : Reg L (fun x => t*f x) :=
  (ofBV (fixed t L)).mul p

theorem Reg.sub (p : Reg L f) (q : Reg L g) : Reg L (fun x => f x-g x) := by
  rw [show (fun x => f x-g x)=(fun x => f x+(-1)*g x) by funext x; grind]
  exact p.add (q.scale _)

#print axioms Reg.mul
end Short.RI

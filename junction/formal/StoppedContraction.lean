import StoppedRun
import StoppedSize
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}

structure Clock (d r h : R) : Prop where
  hc : CompleteUnit R
  base : 0≤d
  charge : 0≤r
  pos : 0<h
  cap : r≤h⁻¹

theorem Clock.inv (q : Clock d r h) : 0<h⁻¹ := inv_pos_iff.mpr q.pos

theorem Clock.live (hc : CompleteUnit R) (l : 0≤d) (i : 0≤r)
    {T₀ : R → Prop} (p : ∀ h,Clock d r h → T₀ h) :
    ∃ e,0<e ∧ ∀ h,0<h → h≤e → T₀ h := by
  have a : 0<r+1:=by grind
  refine ⟨_,inv_pos_iff.mpr a,?_⟩
  intro h j k
  have t:=mul_le_mul_of_nonneg_left k (le_of_lt a)
  rw [Field.mul_inv_cancel (show r+1≠0 by grind)] at t
  apply p
  refine ⟨hc,l,i,j,?_⟩
  apply (mul_le_mul_iff_of_pos_right j).mp
  rw [Field.inv_mul_cancel (by grind)]
  grind

theorem fuelSize (t : within L B f) (b : -B≤v ∧ v≤B) (i : 0≤r) (j : r≤s) :
    within L (s*B) (refuel s r v f) := by
  intro x a
  have p:=mul_le_mul_of_nonneg_left (t x a).1 (show 0≤s-r by grind)
  have q:=mul_le_mul_of_nonneg_left (t x a).2 (show 0≤s-r by grind)
  have :=mul_le_mul_of_nonneg_left b.1 i
  have :=mul_le_mul_of_nonneg_left b.2 i
  unfold refuel;grind

theorem Track.bounded (p : Track c b d e h⁻¹ r W P) (v : Clock d r h)
    (l : 0≤B) (w : Size c b d e B (P 0)) (n : Nat) : Size c b d e B (P n) := by
  induction n with
  | zero => exact w
  | succ n ih =>
    have t:=ih.k 0 ⟨le_refl _,v.base⟩
    obtain ⟨_,q⟩:=p n
    exact sizeMajor q v.hc v.inv l ⟨fuelSize ih.t t v.charge v.cap,fuelSize ih.j t v.charge v.cap,
      fuelSize ih.k t v.charge v.cap,fuelSize ih.a t v.charge v.cap⟩

def site (P : Nat → Arbor.Tree R) (n : Nat) := (P n).back 0

theorem Track.near (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (l : 0≤B) (w : Size c b d e B (mix (-1) (P 0) (Q 0)))
    (n : Nat) : -B≤site P n-site Q n ∧ site P n-site Q n≤B := by
  have t:=((p.mixIn q v.hc (-1)).bounded v l w n).k 0 ⟨le_refl _,v.base⟩
  unfold site;dsimp only [mix,pair] at t; grind
#print axioms Track.near

end Stopped

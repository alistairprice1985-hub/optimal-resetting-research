import BridgeFractions
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def norm (x : R) := mag (real x)
theorem normNN (x : R) : 0≤norm x := magNN _
theorem normPos (p : 0≤x) : norm x=x := magReal p
theorem normSides (x : R) : -norm x≤x ∧ x≤norm x := (coordinates (real x)).1
theorem normNeg (p : x≤0) : norm x= -x := by
  unfold norm
  rw [show real x=real 0-real (-x) by apply Bridge.ext <;> simp <;> grind,Pole.magNeg,magReal (by grind)]
theorem normMul (x y : R) : norm (x*y)=norm x*norm y := by
  unfold norm
  rw [show real (x*y)=real x*real y by apply Bridge.ext <;> simp <;> grind,magMul]
theorem normSub (x y : R) : norm (x-y)≤norm x+norm y := by
  unfold norm
  rw [show real (x-y)=real x-real y by apply Bridge.ext <;> simp <;> grind]
  exact magSub _ _
theorem normOf (a : -b≤x) (u : x≤b) : norm x≤b := by
  by_cases p : 0≤x
  · rw [normPos p];exact u
  rw [normNeg (by grind)];grind
theorem mulWeak (x0 : 0≤x) (z0 : 0≤y) (u : x≤X) (v : y≤Y) : x*y≤X*Y :=
  le_trans (mul_le_mul_of_nonneg_right u z0) (mul_le_mul_of_nonneg_left v (le_trans x0 u))
theorem cprod (a : mag u≤x) (b : mag v≤y) : mag (u*v)≤x*y := by
  rw [magMul];exact mulWeak (magNN _) (magNN _) a b
theorem cnorm (h : mag u≤x) (i : mag v≤y) : mag (u+v)≤x+y :=
  le_trans (magAdd _ _) (by grind)
theorem floorAdd (u v : C R) : mag u ≤ mag (u+v)+mag v := by
  have h := magSub (u+v) v
  rw [show u+v-v=u by apply Bridge.ext <;> simp <;> grind] at h
  exact h
theorem floorSub (u v : C R) : mag u ≤ mag (u-v)+mag v := by
  have h := magAdd (u-v) v
  rw [show u-v+v=u by apply Bridge.ext <;> simp <;> grind] at h
  exact h

def drop (p : Nat → R) := fun i => p (i+1)
def stop (n : Nat) (p : Nat → R) := ∀ i,n≤i → p i=0
def valP (p : Nat → R) : Nat → Map R
  | 0,_ => real 0
  | n+1,z => real (p 0)+z*valP (drop p) n z
def cost (p : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => norm (p 0)+cost (drop p) n

theorem costNN (p : Nat → R) (n : Nat) : 0≤cost p n := by
  induction n generalizing p with
  | zero => exact le_refl _
  | succ n ih => rw [cost];have := ih (drop p);have := normNN (p 0);grind
theorem size (p : Nat → R) (n : Nat) (e : mag z≤1) :
    mag (valP p n z)≤cost p n := by
  induction n generalizing p with
  | zero => rw [cost,valP,magReal (le_refl _)];exact le_refl _
  | succ n ih =>
    rw [cost,valP]
    have q := cprod e (ih (drop p))
    rw [Semiring.one_mul] at q
    exact cnorm (le_refl _) q
theorem realVal (p : Nat → R) (n : Nat) (x : R) : (valP p n (real x)).im=0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [valP,addIm,mulIm,realIm,realIm,ih];grind
#print axioms size
end Optical

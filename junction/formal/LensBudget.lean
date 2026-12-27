import LensPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Witness
variable {S T A₀ I₁ H₁ H₂ : C R}
def base (z S A : C R) := A*(z-real 1)+S
def bottom (u z S A : C R) := (z-real 1)*base z S A*(real 1+u)
def change (z S T A I₁ H₁ H₂ : C R) :=
  (S+A*H₂)*(H₁-I₁)+(T+A*I₁)*(H₂-(z-real 1))
def shift (u z S T A I₁ H₁ H₂ : C R) :=
  change z S T A I₁ H₁ H₂*recip (bottom u z S A)

theorem span (v : 2*mag (S-real 1)≤1) : 1≤2*mag S ∧ mag S≤2 := by
  have a := floorSub S (real 1)
  have b := magAdd (real 1-S) S
  rw [show real 1-S+S=real 1 by apply Bridge.ext <;>simp <;>grind,
    show real 1-S=real 0-(S-real 1) by apply Bridge.ext <;>simp <;>grind,
    Pole.magNeg,magReal zero_le_one] at b
  rw [magReal zero_le_one] at a
  grind

structure Budget (u z S T A I₁ H₁ H₂ : C R) (ε : R) : Prop where
  large : 16≤mag z
  disk : 4*mag u≤1
  s : 2*mag (S-real 1)≤1
  t : 2*mag (T-real 1)≤1
  a : 2*mag (A-real 1)≤1
  ideal : mag I₁≤3*mag z
  first : mag (H₁-I₁)≤ε*mag z
  second : mag (H₂-(z-real 1))≤ε*mag z
  small : ε≤1

theorem baseFloor (l : 16≤mag z) (s : 2*mag (S-real 1)≤1) (a : 2*mag (A₀-real 1)≤1) :
    mag z≤4*mag (base z S A₀) := by
  have h := floorSub z (real 1)
  rw [magReal zero_le_one] at h
  have g := floorAdd (A₀*(z-real 1)) S
  rw [magMul] at g
  have := mul_le_mul_of_nonneg_right (span a).1 (magNN (z-real 1))
  have := (span s).2
  unfold base;grind

theorem bottomFloor (l : 16≤mag z) (h : 4*mag u≤1) (s : 2*mag (S-real 1)≤1)
    (a : 2*mag (A₀-real 1)≤1) : (mag z)^2≤16*mag (bottom u z S A₀) := by
  have j := floorSub z (real 1)
  have i := floorAdd (real 1) u
  rw [magReal zero_le_one] at i j
  have x := mulWeak (magNN z) (magNN z) (show mag z≤2*mag (z-real 1) by grind) (baseFloor l s a)
  have := mul_le_mul_of_nonneg_left (show 1≤2*mag (real 1+u) by grind)
    (mul_nonneg (magNN (z-real 1)) (magNN (base z S A₀)))
  unfold bottom;rw [magMul,magMul];grind

theorem Budget.pos (p : Budget u z S T A₀ I₁ H₁ H₂ ε) : 0<sqn (bottom u z S A₀) := by
  have := bottomFloor p.large p.disk p.s p.a
  have := mul_pos (show 0<mag z by have := p.large;grind) (show 0<mag z by have := p.large;grind)
  unfold sqn;rw [←magSq]
  have h : 0<mag (bottom u z S A₀) := by grind
  have := mul_pos h h;grind

theorem Budget.bound (p : Budget u z S T A₀ I₁ H₁ H₂ ε) :
    mag (shift u z S T A₀ I₁ H₁ H₂)≤256*ε := by
  have l := p.large
  have t := floorSub H₂ (z-real 1)
  have k := magSub z (real 1)
  rw [magReal zero_le_one] at k
  have m := mul_le_mul_of_nonneg_right p.small (magNN z)
  have j : mag H₂≤3*mag z := by have := p.second;grind
  have a := cnorm (span p.s).2 (cprod (span p.a).2 j)
  have b := cnorm (span p.t).2 (cprod (span p.a).2 p.ideal)
  have e : mag (change z S T A₀ I₁ H₁ H₂)≤16*ε*(mag z)^2 := by
    have h := le_trans (magNN _) p.first
    have := mul_le_mul_of_nonneg_right l h
    exact le_trans (cnorm (cprod a p.first) (cprod b p.second)) (by grind)
  let d := bottom u z S A₀
  have k₁ : 0<mag d := by
    have := bottomFloor p.large p.disk p.s p.a
    have := mul_le_mul_of_nonneg_right l (magNN z)
    unfold d;grind
  have b₁ : 0≤ε := by
    apply (mul_le_mul_iff_of_pos_right (show 0<mag z by grind)).mp
    have := le_trans (magNN _) p.first;grind
  have := mul_le_mul_of_nonneg_left (bottomFloor p.large p.disk p.s p.a) b₁
  apply (mul_le_mul_iff_of_pos_right k₁).mp
  rw [←magMul,shift,show ∀ x:C R,x*recip d*d=x*(d*recip d) by
    intros;apply Bridge.ext <;>simp <;>grind,recipMul p.pos,
    show ∀ x:C R,x*real 1=x by intros;apply Bridge.ext <;>simp <;>grind]
  unfold d;grind
#print axioms Budget.bound
end Optical.Lens

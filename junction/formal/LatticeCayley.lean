import LatticeLip
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

/-- A normalized Cayley transform. The two denominators that occur
    in the proof have modulus at least one. -/
structure Chart (a : R) (w y : C R) : Prop where
  disk : mag y≤1
  floor : 1≤mag (real 1+real a*w)
  eq : y*(real 1+real a*w)=w-real 1

theorem ideal (h : 0≤u.re) (e : v*(real 1+u)=u-real 1) : Chart 1 u v := by
  have l : 1≤mag (real 1+u) := by
    have := (coordinates (real 1+u)).1.2
    rw [addRe,realRe] at this;grind
  have j : real 1+real 1*u=real 1+u := by apply Bridge.ext <;> simp <;> grind
  refine ⟨?_,by rw [j];exact l,by rw [j];exact e⟩
  apply (mul_le_mul_iff_of_pos_right (show 0<mag (real 1+u) by grind)).mp
  rw [←magMul,e,Semiring.one_mul]
  apply sq_le (magNN _)
  rw [magSq,magSq];simp only [addRe,subRe,realRe,addIm,subIm,realIm];grind

def normalized (a : R) (z : C R) := real ((1-a)⁻¹)*(real 1-z)

theorem normEq (l : a<1) (z : C R) :
    real (1-a)*normalized a z=real 1-z := by
  have i : real (1-a)*real ((1-a)⁻¹)=real 1 := by
    have := Field.mul_inv_cancel (show 1-a≠0 by grind)
    apply Bridge.ext <;> simp <;> grind
  unfold normalized
  rw [show ∀ x y z:C R,x*(y*z)=x*y*z by intros;apply Bridge.ext <;> simp <;> grind,i]
  apply Bridge.ext <;> simp <;> grind

theorem delayed (i : 0≤a) (l : a<1) (h : mag z≤1) :
    Chart a (normalized a z) (delayMap a z) := by
  have j : norm a<1 := by rw [normPos i];exact l
  have e := normEq l z
  have c : (real 1+real a*normalized a z)*real (1-a)=denom a (real 0-z) := by
    have p := congrArg C.re e
    have q := congrArg C.im e
    apply Bridge.ext <;> simp [denom] at p q ⊢ <;> grind
  refine ⟨Ydisk j h,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right (show 0<mag (real (1-a)) by
      rw [magReal (by grind)];grind)).mp
    rw [←magMul,c,magReal (by grind)]
    have := dFloor (show mag (real 0-z)≤1 by rw [Pole.magNeg];exact h) a
    rw [normPos i] at this;grind
  apply Pole.cancel (show 0<mag (real (1-a)) by rw [magReal (by grind)];grind)
  rw [show ∀ x y z:C R,x*y*z=x*(y*z) by intros;apply Bridge.ext <;> simp <;> grind,c,Yrelation j h]
  have p := congrArg C.re e
  have q := congrArg C.im e
  apply Bridge.ext <;> simp at p q ⊢ <;> grind

theorem divide (h : Chart a u v) (z : C R) :
    mag z≤mag (z*(real 1+real a*u)) := by
  rw [magMul]
  have := mul_le_mul_of_nonneg_left h.floor (magNN z);grind

theorem Chart.change (h : Chart a U V) (p : Chart a u v)
    (l : 0≤a) (k : a≤1) : mag (V-v)≤2*mag (U-u) := by
  have e : (V-v)*(real 1+real a*U)=(real 1-v*real a)*(U-u) := by
    rw [show (V-v)*(real 1+real a*U)=V*(real 1+real a*U)-
        v*(real 1+real a*u)-v*real a*(U-u) by apply Bridge.ext <;> simp <;> grind,h.eq,p.eq]
    apply Bridge.ext <;> simp <;> grind
  apply le_trans (divide h _)
  rw [e,magMul]
  apply mul_le_mul_of_nonneg_right _ (magNN _)
  have := magSub (real 1) (v*real a)
  rw [magReal zero_le_one,magMul,magReal l] at this
  have := mul_le_mul_of_nonneg_right p.disk l
  grind

#print axioms delayed

end Optical.Lattice

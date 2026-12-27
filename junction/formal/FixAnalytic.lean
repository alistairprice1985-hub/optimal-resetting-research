import FixDisk
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q : R → R} {S : R → Prop}
variable {F G : Map R} {o p : C R}

namespace Correction

theorem diskMaximum (hc : CompleteUnit R) (v : 0≤B)
    (h : ∀ z,4*mag z≤1 → Germ 3 F z)
    (edge : ∀ z,4*mag z=1 → mag (F z)≤B) :
    ∀ z,4*mag z≤1 → mag (F z)≤B := by
  have t := Field.mul_inv_cancel (show (4:R)≠0 by grind)
  intro z l
  exact maximum hc (inv_pos_iff.mpr (show (0:R)<4 by grind)) v
    (fun u p => h u (by grind)) (fun u p => edge u (by grind)) z (by grind)

theorem oneStep (hc : CompleteUnit R)
    (h : ∀ z,4*mag z≤1 → Germ (n+1+3) F z)
    (bound : ∀ z,4*mag z≤1 → mag (F z)≤A)
    (small : 8*mag o≤1) :
    ∃ G : Map R, (∀ z,F z=F o+(z-o)*G z) ∧
      (∀ z,4*mag z≤1 → Germ (n+3) G z) ∧
      ∀ z,4*mag z≤1 → mag (G z)≤16*A := by
  have a := bound o (by grind)
  have p := le_trans (magNN _) a
  obtain ⟨G,eq,q⟩ := divided (n:=n+3) (h o (by grind))
  have j (z) (l : 4*mag z≤1) : Germ (n+3) G z := q z (h z l)
  refine ⟨G,eq,j,diskMaximum hc (by grind) (fun z l => (j z l).cut (by omega)) ?_⟩
  intro z l
  have r : 1≤8*mag (z-o) := by
    have t := magAdd (z-o) o
    rw [show z-o+o=z by apply Bridge.ext <;> simp <;> grind] at t
    grind
  have t := mul_le_mul_of_nonneg_right r (magNN (G z))
  have e : F z-F o=(z-o)*G z := by rw [eq z]; apply Bridge.ext <;> simp <;> grind
  have u := magSub (F z) (F o)
  rw [e,magMul] at u
  have := bound z (by grind)
  grind

theorem grow (n : Nat) : 1≤(17:R)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact le_refl _
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem realCap (p : 4*norm x≤1) (u : ∀ z,4*mag z≤1 → mag (F z)≤A) :
    norm ((F (real x)).re)≤A := by
  have := u (real x) p
  have k := (coordinates (F (real x))).1
  exact normOf (by grind) (by grind)

/-- A finite germ order suffices. The factor 17 pays for the absolute
node value and the uniform bound 16 on one divided-difference step. -/
theorem estimate (hc : CompleteUnit R) (d : 8*δ≤1)
    (h : ∀ z,4*mag z≤1 → Germ (n+3) F z)
    (u : ∀ z,4*mag z≤1 → mag (F z)≤A)
    (b : (17:R)^n*A≤e) :
    Book (fun x => 4*norm x≤1) δ n (fun x => (F (real x)).re) e := by
  induction n generalizing F A e with
  | zero =>
    rw [Semiring.pow_zero,Semiring.one_mul] at b
    have p := u (real 0) (by rw [magReal (le_refl _)]; grind)
    exact ⟨le_trans (magNN _) (le_trans p b),fun x l => le_trans (realCap l u) b⟩
  | succ n ih =>
    have p := u (real 0) (by rw [magReal (le_refl _)]; grind)
    have a := le_trans (magNN _) p
    have v := mul_le_mul_of_nonneg_right (grow (R:=R) n) a
    rw [Semiring.pow_succ] at b
    have l : A≤e := by grind
    refine ⟨⟨le_trans a l,fun x w => le_trans (realCap w u) l⟩,?_⟩
    intro x w j
    have sm : 8*mag (real x)≤1 := by change 8*norm x≤1; grind
    obtain ⟨G,eq,r,q⟩ := oneStep hc h u sm
    have t := realCap w u
    refine ⟨_,?_,ih r q (by grind)⟩
    intro y _
    have m := congrArg C.re (eq (real y))
    simp only [addRe,mulRe,subRe,subIm,realRe,realIm] at m
    grind (ematch := 0)

end Correction

theorem diskBook (hc : CompleteUnit R) (d : 8*δ≤1)
    (h : ∀ z,4*mag z≤1 → ∀ j, Germ j F z)
    (u : ∀ z,4*mag z≤1 → mag (F z)≤A)
    (b : (17:R)^n*A≤e)
    (realPart : ∀ x,4*norm x≤1 → f x=(F (real x)).re) :
    Book (fun x => 4*norm x≤1) δ n f e :=
  (Correction.estimate hc d (fun z l => h z l _) u b).congr (fun x l => (realPart x l).symm)

#print axioms diskBook
end Optical.Taper

import TaperNodes
import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}
open Brouwer (Scalar ContinuousOn Supported Near)


def Pointwise (m : Nat) (Ω : (Nat → R) → Prop) (S : R → Prop)
    (φ : (Nat → R) → R → R) :=
  ∀ y, S y → Scalar m Ω (fun U => φ U y)

/-- All nodes are approached within S, from the right here. -/
def Room (S : R → Prop) (δ : R) :=
  ∀ x, S x → norm x≤δ → ∀ r : R, 0<r → ∃ y, S y ∧ x<y ∧ y-x<r

theorem quarter_room (h : 8*δ≤1) (s : ∀ x, 4*norm x≤1 → S x) : Room S δ := by
  intro x _ u r p
  have := Field.mul_inv_cancel (show (8:R)≠0 by grind)
  obtain ⟨d,l,k,j⟩ := smaller (inv_pos_iff.mpr (show (0:R)<8 by grind)) p
  refine ⟨x+d,s _ ?_,by grind,by grind⟩
  have v := triangle x d; rw [normPos (le_of_lt l)] at v; grind

theorem Pointwise.away (ct : Pointwise m Ω S φ) (hx : S x)
    (eq : ∀ U, Ω U → ∀ y, S y → φ U y=φ U x+(y-x)*ψ U y)
    (hy : S y) (l : y≠x) : Scalar m Ω (fun U => ψ U y) := by
  have k := ((ct y hy).sub (ct x hx)).mul (Scalar.const (y-x)⁻¹)
  have r (U) (s : Ω U) : (φ U y-φ U x)*(y-x)⁻¹=ψ U y := by
    have t : φ U y-φ U x=ψ U y*(y-x) := by have := eq U s y hy; grind
    rw [t,Semiring.mul_assoc,Field.mul_inv_cancel (show y-x≠0 by grind),Semiring.mul_one]
  intro U a e p
  obtain ⟨d,t,v⟩ := k U a e p
  refine ⟨d,t,?_⟩; intro V b u
  have w := v V b u
  simp only [r U a,r V b] at w; exact w

theorem Book.lipschitz (h : Book S δ (n+1) f E) (hx : S x) (hy : S y)
    (l : norm x≤δ) : norm (f y-f x)≤norm (y-x)*E := by
  obtain ⟨g,w,a⟩ := h.2 x hx l
  have t : f y-f x=(y-x)*g y := by have := w y hy; grind
  rw [t,normMul]
  exact mul_le_mul_of_nonneg_left (le_trans (a.val hy)
    (by have := normNN (f x); grind)) (normNN _)

/-- The extra Book level controls the value of the divided quotient
at the removed node, uniformly over parameters. -/
theorem Pointwise.quotient (ct : Pointwise m Ω S φ) (room : Room S δ)
    (hx : S x) (l : norm x≤δ) (p : 0≤E)
    (eq : ∀ U, Ω U → ∀ y, S y → φ U y=φ U x+(y-x)*ψ U y)
    (tail : ∀ U, Ω U → Book S δ (n+1) (ψ U) E) : Pointwise m Ω S ψ := by
  intro y hy
  by_cases j : y=x
  · subst y
    intro U u e h
    have v : 0<4*(E+1) := mul_pos (by grind) (by grind)
    obtain ⟨z,s,k,d⟩ := room x hx l _ (mul_pos h (inv_pos_iff.mpr v))
    have t := (lt_mul_inv_iff_mul_lt _ _ v).mp d
    have w (V) (b : Ω V) : -(z-x)*E≤ψ V z-ψ V x ∧ ψ V z-ψ V x≤(z-x)*E := by
      have a := (tail V b).lipschitz hx s l
      rw [normPos (show 0≤z-x by grind)] at a
      have := normSides (ψ V z-ψ V x); grind
    have hp : 0<e*(2:R)⁻¹ := mul_pos h (inv_pos_iff.mpr (by grind))
    obtain ⟨r,rp,q⟩ := ct.away hx eq s (by grind) U u _ hp
    refine ⟨r,rp,?_⟩; intro V b i
    have := w U u; have := w V b; have := q V b i
    have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
    grind (ematch := 0)
  exact ct.away hx eq hy j

theorem peelFamily (room : Room S δ) (ct : Pointwise m Ω S φ)
    (hx : S x) (l : norm x≤δ) (p : 0≤E)
    (bound : ∀ U, Ω U → W U≤E)
    (bk : ∀ U, Ω U → Book S δ (n+2) (φ U) (W U)) :
    ∃ ψ, Pointwise m Ω S ψ ∧
      (∀ U, Ω U → ∀ y, S y → φ U y=φ U x+(y-x)*ψ U y) ∧
      ∀ U, Ω U → Book S δ (n+1) (ψ U) (W U-norm (φ U x)) := by
  have g (U) : ∃ f : R → R, Ω U →
      (∀ y, S y → φ U y=φ U x+(y-x)*f y) ∧ Book S δ (n+1) f (W U-norm (φ U x)) := by
    by_cases u : Ω U
    · obtain ⟨f,w,a⟩ := (bk U u).2 x hx l
      exact ⟨f,fun _ => ⟨w,a⟩⟩
    exact ⟨fun _ => 0,by intro h; contradiction⟩
  let ψ := fun U => Classical.choose (g U)
  have h (U) (u : Ω U) := Classical.choose_spec (g U) u
  have e : ∀ U, Ω U → ∀ y, S y → φ U y=φ U x+(y-x)*ψ U y := fun U u => (h U u).1
  refine ⟨ψ,ct.quotient (n:=n) room hx l p e ?_,e,fun U u => (h U u).2⟩
  intro U u
  exact (h U u).2.mono (by have := bound U u; have := normNN (φ U x); grind)

#print axioms peelFamily
end Optical.Taper

import BernDerivative
import BernVariance
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}


/-- Degree n smoothing uses n+1 equal cells and n+2 samples of the primitive. -/
def mesh (n : Nat) (X : R) := X*((n+1:Nat):R)⁻¹

def point (n : Nat) (X : R) (i : Nat) := mesh n X*(i:R)

noncomputable def data (n : Nat) (X : R) (w : R → R) (i : Nat) := I w (point n X i)

noncomputable def smooth (n : Nat) (X : R) (w : R → R) :=
  slope (data n X w) (n+1) X⁻¹

theorem smooth_poly (n : Nat) (X : R) (w : R → R) : Polynomial (smooth n X w) :=
  .mul (.const _) (polynomial (diff (data n X w)) n X⁻¹)

theorem mesh_pos (hx : 0<X) (n : Nat) : 0<mesh n X :=
  mul_pos hx (inv_pos_iff.mpr (cast_pos n))

theorem mesh_eq (X : R) (n : Nat) : mesh n X*((n+1:Nat):R)=X := by
  have p : (0:R)<((n+1:Nat):R) := cast_pos n
  unfold mesh
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)]; grind

theorem factor_eq (hx : 0<X) (n : Nat) :
    ((n+1:Nat):R)*X⁻¹*mesh n X=1 := by
  have := mesh_eq X n
  have z := Field.mul_inv_cancel (a:=X) (by grind)
  grind

theorem point_range (hx : 0<X) {i : Nat} (hi : i≤n+1) : Inside X (point n X i) := by
  have v := le_of_lt (mesh_pos hx n)
  refine ⟨mul_nonneg v (cast_nn i),?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (castLe hi) v) (by rw [mesh_eq]; exact le_refl _)

theorem point_step (X : R) (n i : Nat) :
    point n X (i+1)-point n X i=mesh n X := by
  unfold point; rw [Semiring.natCast_succ]; grind

theorem unit (hx : 0<X) (l : Inside X x) : 0≤X⁻¹*x ∧ X⁻¹*x≤1 := by
  have a := le_of_lt (inv_pos_iff.mpr hx)
  refine ⟨mul_nonneg a l.1,?_⟩
  have := mul_le_mul_of_nonneg_left l.2 a
  rw [Field.inv_mul_cancel (by grind)] at this
  exact this

theorem diff_range (p : Segment w X K) (n : Nat) (i : Nat) (hi : i≤n) :
    mesh n X≤diff (data n X w) i ∧ diff (data n X w) i≤mesh n X*K := by
  have a := point_range (n:=n) p.len (show i≤n+1 by omega)
  have b := point_range (n:=n) p.len (show i+1≤n+1 by omega)
  have c := point_step X n i
  have := mesh_pos p.len n
  have u := increments p a.1 (by grind) b.2
  rw [c] at u
  exact u

theorem smooth_range (p : Segment w X K) (n : Nat) (l : Inside X x) :
    1≤smooth n X w x ∧ smooth n X w x≤K := by
  have u := unit p.len l
  have v := range u.1 u.2 (diff_range p n)
  have r := le_of_lt (mul_pos (cast_pos n) (inv_pos_iff.mpr p.len))
  have q := mul_le_mul_of_nonneg_left v.1 r
  have j := mul_le_mul_of_nonneg_left v.2 r
  rw [factor_eq p.len n] at q
  rw [←Semiring.mul_assoc, factor_eq p.len n, Semiring.one_mul] at j
  exact ⟨q,j⟩

theorem segment (p : Segment w X K) (n : Nat) : Segment (smooth n X w) X K :=
  ⟨p.complete,p.len,⟨(smooth_poly n X w).reg p.complete X, fun _ l => (smooth_range p n l).1⟩,
    fun _ l => (smooth_range p n l).2⟩

theorem primitive (p : Segment w X K) (n : Nat) (l : Inside X x) :
    I (smooth n X w) x = B (data n X w) (n+1) (X⁻¹*x) := by
  have z := (derivative p.complete X (data n X w) (n+1) X⁻¹).eqn x l
  have a : data n X w 0=0 := by
    unfold data point
    rw [Semiring.natCast_zero, Semiring.mul_zero, p.speed.variation.zero p.complete (le_of_lt p.len)]
  rw [Semiring.mul_zero,atZero,a] at z
  unfold smooth
  grind

theorem total (p : Segment w X K) (n : Nat) : I (smooth n X w) X = I w X := by
  rw [primitive p n ⟨le_of_lt p.len,le_refl _⟩,Field.inv_mul_cancel (by have := p.len; grind),atOne]
  unfold data point; rw [mesh_eq]

end Bern


import WitnessOperator
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

open Moments
variable {g m f S V : Table R}

theorem argDer {f g : R → R} (h : Der f g) (p : 0<a) (q : a≤1) :
    Der (fun x => f (a*x)) (fun x => a*g (a*x)) := by
  intro x hx
  obtain ⟨d,l,w,b,e⟩ := h (a*x) (mul_pos p hx)
  have z : Bdd (fun y t => w y (a*t)) := by
    obtain ⟨B,b,w1⟩ := b
    refine ⟨B,b,?_⟩
    intro y t h1 h2 h3 h4
    have := mul_le_mul_of_nonneg_left h3 (le_of_lt p)
    have := mul_le_mul_of_nonneg_left h4 (le_of_lt p)
    exact w1 _ _ h1 h2 (by grind) (by grind)
  refine ⟨d,l,_,(Bdd.const (a^2)).mul z,?_⟩
  intro t h1 h2
  have := mul_lt_mul_of_pos_left h1 p
  have := mul_lt_mul_of_pos_left h2 p
  have := mul_le_mul_of_nonneg_right q (le_of_lt l)
  dsimp only
  rw [show a*(x+t)=a*x+a*t by grind,e _ (by grind) (by grind)]
  grind

def resize (a b : R) (m : Table R) : Table R :=
  fun i x => b*a^i*m i (a*x)

def mult (a : R) (m : Table R) : Table R := fun i x => a*m i x

theorem multLadder (b : R) (h : Ladder m n) : Ladder (mult b m) n := by
  intro i hi
  apply ((Der.const b).mul (h i hi)).eq
  intro x
  unfold mult
  grind

theorem resizeLadder (p : 0<a) (q : a≤1) (b : R) (h : Ladder m n) :
    Ladder (resize a b m) n := by
  intro i hi
  apply ((Der.const (b*a^i)).mul (argDer (h i hi) p q)).eq
  intro x
  unfold resize
  rw [Semiring.pow_succ]
  grind

def op (S V : Table R) : Table R :=
  let f := convolution S (Count.velocity (Count.velocity V))
  let g := convolution (Count.velocity S) (Count.velocity V)
  fun i x => f i x+2*g i x

theorem opValue (S V : Table R) (x : R) : op S V 0 x=operator S V x := by
  unfold op operator
  rw [convZero,convZero]
  simp only [Count.velocity,Semiring.natCast_succ,Semiring.natCast_zero]
  grind

theorem opLadder (l : Ladder S (n+1)) (d : Ladder V (n+2)) : Ladder (op S V) n := by
  have a := multiply (truncated l (show n≤n+1 by omega)) (motion (motion d))
  have b := multLadder 2 (multiply (motion l) (truncated (motion d) (show n≤n+1 by omega)))
  intro i hi
  apply ((a i hi).add (b i hi)).eq
  intro x
  unfold mult op
  grind

theorem inverseScale (p : 1≤K) : 0<K⁻¹ ∧ K⁻¹≤1 := by
  have h : 0<K := by grind
  exact ⟨inv_pos_iff.mpr h,(mul_le_mul_iff_of_pos_left h).mp
    (by rw [Field.mul_inv_cancel (by grind)]; grind)⟩

theorem resizeAt (p : 0<K) (b : R) (m : Table R) (i : Nat) (x : R) :
    resize K⁻¹ b m i (K*x)=b*(K⁻¹)^i*m i x := by
  unfold resize
  rw [←Semiring.mul_assoc K⁻¹ K x,Field.inv_mul_cancel (by grind),Semiring.one_mul]

theorem scaleOp (p : 0<K) (S m : Table R) (x : R) :
    K^3*op (resize K⁻¹ 1 S) (resize K⁻¹ K⁻¹ m) 0 (K*x) = operator S m x := by
  rw [opValue]
  unfold operator
  simp only [resizeAt p,Semiring.pow_zero,Semiring.pow_succ]
  have := Field.mul_inv_cancel (show K≠0 by grind)
  grind

#print axioms scaleOp

end Witness

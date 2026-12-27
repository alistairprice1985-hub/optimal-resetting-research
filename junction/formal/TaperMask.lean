import FixEdge
import LatticeUniform
import LatticeEval
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Lattice
open Brouwer (Scalar)
def mask (d : R) (p : Nat → R) := fun i => (1-d)*p i-(-(1+d))*put 0 p i

theorem Deck.null (h : 0≤A) : Deck n A (fun _ => 0) := by
  have q : norm ((0:R)-0)≤A := by rw [normPos (by grind)];grind
  exact ⟨fun _ _ => rfl,q,fun _ => q⟩

theorem Edge.delay (h : Edge p 0 A) : Edge (put 0 p) 0 A := by
  constructor
  · rw [put,normPos (by grind)];have := le_trans (normNN _) h.init;grind
  intro i
  cases i with
  | zero => exact h.init
  | succ i => exact h.diff i

theorem Deck.masked (u : Deck m A p) (l : 0≤d) (h : d≤1) :
    Deck (m+1) (2*A) (mask d p) := by
  have j (x y : R) (a : norm x≤A) (b : norm y≤A) :
      norm ((1-d)*x-(-(1+d))*y)≤2*A := by
    have v:=normSub ((1-d)*x) ((-(1+d))*y)
    rw [normMul,normMul,minus,normPos (show 0≤1-d by grind),normPos (show 0≤1+d by grind)] at v
    have := mul_le_mul_of_nonneg_left a (show 0≤1-d by grind)
    have := mul_le_mul_of_nonneg_left b (show 0≤1+d by grind)
    grind
  refine ⟨?_,?_,?_⟩
  · intro i e
    cases i with
    | zero => omega
    | succ i => rw [mask,put,u.1 (i+1) (by omega),u.1 i (by omega)];grind
  · have e:=j _ _ u.2.init u.2.delay.init
    rw [show mask d p 0-0=(1-d)*(p 0-0)-(-(1+d))*(put 0 p 0-0) by unfold mask;grind];exact e
  intro i
  rw [show mask d p (i+1)-mask d p i=
    (1-d)*(p (i+1)-p i)-(-(1+d))*(put 0 p (i+1)-put 0 p i) by unfold mask;grind]
  exact j _ _ (u.2.diff i) (u.2.delay.diff i)

theorem maskAt (h : stop m p) (d : R) (u : Bridge.C R) :
    valP (mask d p) (m+1) u=(real (1-d)+real (1+d)*u)*valP p m u := by
  unfold mask
  rw [Lattice.evalLinear,(extensionP h u).2,valP,put,show drop (put 0 p)=p from rfl]
  apply Bridge.ext <;> simp <;> grind

theorem maskContinuous (m : Nat) (A d : R) (i : Nat) :
    Scalar m (Deck m A) (fun p => mask d p i) := by
  have h (j : Nat) : Scalar m (Deck m A) (fun p => p j) :=
    (supported_coord j).restrict (fun _ h => h.1)
  have v : Scalar m (Deck m A) (fun p => put 0 p i) := by
    cases i with
    | zero => exact Scalar.const 0
    | succ i => exact h i
  exact ((Scalar.const _).mul (h i)).sub ((Scalar.const _).mul v)

end Optical.Taper

import SmoothLimit
import LatticeTolerance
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

open Short.Vol Short.RI Correct.Barrier
open Lens
variable {w₀ w₁ : R → R} {P Q J T : R → Bridge.C R} {Z : Bridge.C R}
variable {U V : Map R} {ε : R}

theorem modulusScaled (p : 0<K) (l : 0≤e) (i : 0≤r) (j : r≤s) (X : R) :
    r*e*modulus r K X≤r*e*modulus s K X := by
  have :=mul_le_mul_of_nonneg_right j (mul_nonneg (le_of_lt p) (sq_nonneg (a:=X)))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg i l)
  unfold modulus;grind

structure Envelope (L X K e ε : R) : Prop where
  long : 1≤L
  kp : 0<K
  ep : 0<e
  fit : e*(L+1)*modulus (L^2) K X≤ε

theorem envelope (p : 0<K) (v : 0<ε) (l : 1≤L) (X : R) :
    ∃ e, Envelope L X K e ε := by
  obtain ⟨h,hp,k⟩:=Lattice.shrink v ((L+1)*modulus (L^2) K X)
  exact ⟨h,l,p,hp,by rw [Semiring.mul_assoc];exact k _ hp (le_refl _)⟩

theorem Envelope.restricted (q : Envelope L X K e ε) (i : 0≤r) (j : r≤L^2)
    (u : 0≤x) (b : r≤x*(L+1)) :
    r*e*modulus r K X≤ε*x := by
  have h:=modulusScaled q.kp (le_of_lt q.ep) i j X
  have m:=mul_le_mul_of_nonneg_right b
    (le_of_lt (mul_pos q.ep (modulusPos q.kp (sq_nonneg (a:=L)) X)))
  have :=mul_le_mul_of_nonneg_right q.fit u
  grind

theorem Envelope.cost (q : Envelope L X K e ε) (i : 0≤r) (j : r≤1) :
    r*e*modulus r K X≤ε := by
  have l:=q.long
  have :=sq_nonneg (a:=L-1)
  have :=q.restricted i (by grind) zero_le_one (by grind)
  grind

theorem Envelope.edge (q : Envelope L X K e ε) (i : 0≤r) (z : B*r=x^2-1)
    (bp : 1≤B) (a : 1≤x) (b : x≤L) : r*e*modulus r K X≤ε*(x-1) := by
  have l:=mul_le_mul_of_nonneg_right bp i
  have m:=mul_le_mul_of_nonneg_left b (show 0≤x-1 by grind)
  have :=DiskProof.powWeak (show 0≤x by grind) b 2
  exact q.restricted i (by grind) (by grind) (by grind)

theorem smoothReal {p : Segment w₀ X K} {q : Segment w₁ X K}
    (u : Solver p) (v : Solver q) (i : 0≤r) (z : B*r=x^2-1)
    (bp : 1≤B) (a : 1≤x) (b : x≤L)
    (j : Envelope L X K e ε) (h : nearWeight X e w₀ w₁) :
    r*u.model.rho r-ε*(x-1)≤r*v.model.rho r := by
  have :=realLimit u v i h (le_of_lt j.ep)
  have :=(normSides (r*u.model.rho r-r*v.model.rho r)).2
  have := j.edge i z bp a b;grind
#print axioms smoothReal

end Optical.Taper

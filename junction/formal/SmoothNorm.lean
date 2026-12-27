import SmoothSpeed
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

theorem boxMag (a b : R) (k : 0≤K) (u : -K≤a ∧ a≤K) (v : -K≤b ∧ b≤K)
    (z : Bridge.C R) (w : z.re=a) (h : z.im=b) : mag z≤2*K := by
  have m:=magSq z
  rw [w,h] at m
  have :=mul_nonneg (show 0≤K+a by grind) (show 0≤K-a by grind)
  have :=mul_nonneg (show 0≤K+b by grind) (show 0≤K-b by grind)
  by_cases l : 2*K<mag z
  · have :=mul_pos (show 0<mag z-2*K by grind) (show 0<mag z+2*K by grind)
    have :=sq_nonneg (a:=K)
    grind
  grind

theorem cpBound (p : CP L P Q) (hc : CompleteUnit R) (v : Inside L x)
    (h : ∀ t,0<t → t<L → mag (Q t)≤K) (k : 0≤K) :
    mag (P L-P x)≤2*(K*L) := by
  obtain ⟨a,b,f,g,y⟩ := p
  have w (t : R) (l : 0<t) (e : t<L) : (-K≤a t ∧ a t≤K) ∧ (-K≤b t ∧ b t≤K) := by
    obtain ⟨u,v⟩:=y t l e
    have :=coordinates (Q t)
    have :=h t l e
    grind
  exact boxMag _ _ (mul_nonneg k (le_trans v.1 v.2))
    (incAbs f hc v (fun _ l e => (w _ l e).1) k) (incAbs g hc v (fun _ l e => (w _ l e).2) k)
    _ rfl rfl

theorem cpFlip (p : CP L P Q) (hc : CompleteUnit R) (v : Inside L x)
    (h : ∀ t,0<t → t<L → mag (Q t)≤K) (k : 0≤K) :
    mag (P x-P L)≤2*(K*L) := by
  have a:=cpBound p hc v h k
  have q : P x-P L=real (-1)*(P L-P x) := by apply Bridge.ext <;>simp <;>grind
  rw [q,magMul,show mag (real (-1:R))=1 by
    change norm (-1:R)=1;rw [normNeg (by grind)];grind,Semiring.one_mul]
  exact a

theorem gradBound (r : IV w₀ L Z P Q) (d : Segment w₀ L K)
    (j : 0≤Z.re) (q : Q L=real 0) (p : P 0=real 1) (i : Inside L x) :
    mag (Q x)≤2*(mag Z*K*L) := by
  have nn:=mul_nonneg (magNN Z) (le_of_lt d.bound)
  have m:=cpFlip r.velocity d.complete i (K:=mag Z*K) (by
    intro t low high
    have b : Inside L t:=⟨le_of_lt low,le_of_lt high⟩
    have h:=relaxed r d.complete d.nn j q p b
    rw [magMul,magMul,magReal (d.nn _ b)]
    have :=mul_le_mul_of_nonneg_left (d.upper t b) (magNN Z)
    have :=mul_le_mul_of_nonneg_left h (mul_nonneg (magNN Z) (d.nn t b))
    grind) nn
  rw [q,show Q x-real 0=Q x by apply Bridge.ext <;>simp <;>grind] at m
  exact m

#print axioms gradBound

end Optical.Taper

import BoundaryData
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

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

/-- The discrepancy from the unit speed is divisible by x^k. -/
def Matched (k : Nat) (w : R → R) := ∃ v, Polynomial v ∧ ∀ x, w x=1+x^k*v x

theorem factor (f : Nat → R) (n k : Nat) (a c : R)
    (h : ∀ i, i<k → i≤n → f i=a) :
    ∃ v, Polynomial v ∧ ∀ x, Bern.B f n (c*x)=a+x^k*v x := by
  induction n generalizing k f with
  | zero =>
    by_cases i : k=0
    · subst k
      refine ⟨_,Polynomial.const (f 0-a),?_⟩
      intro x;rw [Bern.B,Semiring.pow_zero];grind
    refine ⟨_,Polynomial.const 0,?_⟩
    intro x;rw [Bern.B,h 0 (by omega) (by omega)];grind
  | succ n ih =>
    cases k with
    | zero =>
      refine ⟨_,(polynomial f (n+1) c).add (Polynomial.const (-a)),?_⟩
      intro x;rw [Semiring.pow_zero];grind
    | succ k =>
      obtain ⟨u,pu,eu⟩:=ih f (k+1) (fun i j l=>h i j (by omega))
      obtain ⟨v,pv,ev⟩:=ih (fun i=>f (i+1)) k (fun i j l=>h (i+1) (by omega) (by omega))
      have q : Polynomial (fun x=>1-c*x) := by
        rw [show (fun x=>1-c*x)=(fun x=>1+(-c)*x) by funext;grind]
        exact .add (.const _) (.mul (.const _) .ident)
      refine ⟨_,(q.mul pu).add ((Polynomial.const c).mul pv),?_⟩
      intro x
      rw [Bern.B,eu,ev,Semiring.pow_succ]
      grind

theorem paintMatched (hx : 0<X) (w : R → R) (k n : Nat) : Matched k (paint k n X w) := by
  have h (i) (hi : i<k) (_ : i≤n) : Bern.diff (pinned k n X w) i=Bern.mesh n X := by
    unfold Bern.diff pinned
    rw [Nat.min_eq_left (show i+1≤k by omega),Nat.min_eq_left (show i≤k by omega)]
    have :=point_step X n i
    grind
  obtain ⟨v,pv,ev⟩:=factor _ n k _ X⁻¹ h
  refine ⟨_,(Polynomial.const (((n+1:Nat):R)*X⁻¹)).mul pv,?_⟩
  intro x
  unfold paint Bern.slope
  rw [Nat.succ_sub_one,ev]
  have :=factor_eq hx n
  grind

#print axioms paintMatched
end Boundary

end Optical.Taper

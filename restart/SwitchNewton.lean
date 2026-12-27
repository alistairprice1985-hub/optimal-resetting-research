import SwitchModel
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}

namespace P
noncomputable def jet (p : P R) : Nat → P R
| 0 => p
| i+1 => (jet p i).der

theorem jetDer (p : P R) (i : Nat) : p.der.jet i = p.jet (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [jet,ih]; rfl

theorem jetForm (p : P R) {m : Bool} (h : Form m (n+k) p.val) :
    Form m k (p.jet n).val := by
  induction n generalizing p with
  | zero => rw [Nat.zero_add] at h; exact h
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega] at h
    rw [←jetDer]; exact ih _ (h.deriv p.diff)

/-- Raw derivative version of the log concavity input for G(x)=xB(x).
Includes the harmless constant and out-of-range terminal minors. -/
def LC (p : P R) (n : Nat) :=
  ∀ i, i<n → (p.jet i).val 0*(p.jet (i+2)).val 0 ≤ ((p.jet (i+1)).val 0)^2

theorem productJet (p t : P R) (e : ∀ x, t.val x=x*p.val x) (i : Nat) :
    ∀ x, (t.jet (i+1)).val x = x*(p.jet (i+1)).val x+((i:R)+1)*(p.jet i).val x := by
  induction i with
  | zero =>
    intro x
    have a := t.diff
    rw [funext e] at a
    have h := a.unique (Diff.id.mul p.diff) x
    simp only [jet,Semiring.natCast_zero]; grind
  | succ i ih =>
    intro x
    have a := (t.jet (i+1)).diff
    rw [funext ih] at a
    have g := a.unique ((Diff.id.mul (p.jet (i+1)).diff).add
      ((Diff.const ((i:R)+1)).mul (p.jet i).diff)) x
    rw [Semiring.natCast_succ]
    rw [show t.jet (i+1+1)=(t.jet (i+1)).der from rfl,show p.jet (i+1+1)=(p.jet (i+1)).der from rfl]
    change (t.jet (i+1)).der.val x = _ at g
    rw [g]
    rw [show (p.jet i).der=p.jet (i+1) from rfl]; grind

theorem positiveJet (p : P R) (h : Form true n p.val) (i : Nat) (l : i<n) :
    0 < (p.jet i).val 0 := by
  have j : Form true (i+(n-i)) p.val := by rw [Nat.add_sub_of_le (by omega)]; exact h
  exact ((p.jetForm j).sign _ (le_refl _)).2 (by omega)

theorem natBound (i : Nat) : 0 ≤ (i:R) := by
  induction i with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ i ih => rw [Semiring.natCast_succ]; grind

theorem LC.minor {p t : P R} (e : ∀ x, t.val x=x*p.val x)
    (h : Form true n p.val) (v : t.LC n) (i : Nat) (l : i<n) :
    0 < ((t.jet i).wr (p.jet i)).val 0 := by
  have q := p.positiveJet h i l
  have b := v i l
  rw [productJet p t e (i+1),productJet p t e i,Semiring.natCast_succ] at b
  change 0 < (t.jet (i+1)).val 0*(p.jet i).val 0 -
    (t.jet i).val 0*(p.jet (i+1)).val 0
  rw [productJet p t e i]
  have a := natBound (R:=R) i
  have z := mul_pos (show 0<(i:R)+1 by grind) (mul_pos q q)
  apply (mul_lt_mul_iff_of_pos_left (show 0<(i:R)+2 by grind)).mp
  grind

end P

theorem fromMinors {p t : P R}
    (v : ∀ i, i<n → 0 < ((t.jet i).wr (p.jet i)).val 0) : Newton n p t := by
  induction n generalizing p t with
  | zero => exact True.intro
  | succ n ih =>
    refine ⟨v 0 (by omega),ih ?_⟩
    intro i l
    rw [P.jetDer,P.jetDer]
    exact v _ (by omega)

theorem fromNewton {p t : P R} (e : ∀ x, t.val x=x*p.val x)
    (h : Form true n p.val) (v : t.LC n) : Newton n p t :=
  fromMinors (P.LC.minor e h v)

#print axioms fromNewton
end Switch

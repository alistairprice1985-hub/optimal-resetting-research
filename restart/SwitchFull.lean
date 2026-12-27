import SwitchProof
import SwitchRepeated
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open FiniteChain SerialGraph

theorem rightLimit (u : Expr f) (h : ∀ x, 0<x → f x ≤ 0) : f 0 ≤ 0 := by
  by_cases z : 0<f 0
  · obtain ⟨a,b,e⟩ := u.regular 0
    obtain ⟨d,dp,j⟩ := keepsign z (le_refl _) zero_le_one b
    obtain ⟨x,xp,xl,_⟩ := smaller dp dp
    have v := j x (by grind) xl
    have := e x
    have := h x xp
    have : (0:R)+x=x := by grind
    grind
  grind

theorem Generator.logConcave {D : Matrix R} (h : Generator xs D) :
    (characteristic xs D).LC xs.length := by
  let q := characteristic xs D
  intro j _
  have p := ((q.jet (j+2)).poly.mul (q.jet j).poly).sub
    ((q.jet (j+1)).poly.mul (q.jet (j+1)).poly)
  have u := rightLimit p (by
    intro x xp
    have v := (h.family xp).curvature j
    change q.d (j+2) x*q.d j x-q.d (j+1) x*q.d (j+1) x≤0
    unfold q; grind)
  unfold q at u; grind

theorem matrixNewton : ConservativeNewton R := by
  intro xs D nd off row z e
  have w : z=characteristic xs D := by
    have r : z.val=char xs D := by
      funext x; rw [e,valueAt]; rfl
    cases z
    unfold characteristic
    congr
  rw [w]
  exact Generator.logConcave ⟨nd,off,fun i hi => by rw [row i hi]; grind⟩

theorem upper (hc : CompleteUnit R)
    (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : Physical H xs p t)
    (bs : List (Block R)) (ord : bs.Pairwise (fun s u => u.cost<s.cost))
    (mins : ∀ b ∈ bs, Qualified (withDelay H xs p t) b) :
    weight bs ≤ (xs.length-1)/2 :=
  switches hc matrixNewton hH nd hp norm ok bs ord mins

theorem lower (hc : CompleteUnit R) (cp : 0<c) (k : Nat) :
    ∃ (H : Mat R) (xs : List Nat) (p : Nat → R → R) (rs : List R),
      Ready H xs p (2*k+1) ∧ rs.length=k+1 ∧ rs.Pairwise (· < ·) ∧
      (∀ x, Min (withDelay H xs p 0) c x ↔ x ∈ rs) ∧
      ∀ e, 0<e → e≠c → ∃ x, Min (withDelay H xs p 0) e x ∧
        ∀ y, Min (withDelay H xs p 0) e y → x=y :=
  sharp hc matrixNewton cp k

#print axioms matrixNewton
#print axioms upper
#print axioms lower
end Switch

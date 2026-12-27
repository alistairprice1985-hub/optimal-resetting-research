import BridgePath
import BridgePole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {M : R} {z' : C R}

structure Cut (q : Model R) (t : R) (n k : Nat) : Prop where
  left : ∀ i, n ≤ i → 100*t^2 < q.x.μ i
  right : ∀ i, k ≤ i → 100*t^2 < q.y.μ i

def Q (q : Model R) (t : R) (n k : Nat) (z : C R) :=
  clear q.x (t^2) n z * clear q.y (t^2) k z

theorem Reference.qbound (p : Reference q r M) (ht : 0 < t)
    (s : mag z' ≤ 90*t^2) (n k : Nat) : mag (Q q t n k z') ≤ 90^(n+k) := by
  unfold Q
  rw [magMul,Semiring.pow_add]
  exact Count.product (magNN _) (magNN _) (p.left.qbound (square ht) s _)
    (p.right.qbound (square ht) s _)

theorem Reference.jtri (p : Reference q r M) (t : R) (n k : Nat) (z : C R) :
    let a := mag (clear q.x (t^2) n z)
    let b := mag (clear q.y (t^2) k z)
    let A := a*mag (q.x.response z)
    let B := b*mag (q.y.response z)
    mag (Q q t n k z*mean q z) ≤ q.P.f 0 (mag z)*(a*b)+q.S.f 0 (mag z)*(A*b)+
      q.V.f 0 (mag z)*(B*a)+q.W.f 0 (mag z)*(mag z*A*B) := by
  dsimp only
  have v := mul_le_mul_of_nonneg_left (p.tri z) (magNN (Q q t n k z))
  rw [magMul]
  apply le_trans v
  unfold Q
  rw [magMul]
  grind

theorem Reference.jbound (p : Reference q r M) (ht : 0 < t) (h : 16*t^2 ≤ r)
    (s : mag z' ≤ 90*t^2) (split : Cut q t n k) (notreal : z'.im ≠ 0) :
    t^2*mag (Q q t n k z'*mean q z') ≤ 2^64*36000*r*90^(n+k)*M := by
  have sq := square ht
  have hr : 0 < r := by grind
  have p1 := p.left.side (by grind) sq s (notReal _ notreal _) split.left
  have p2 := p.right.side (by grind) sq s (notReal _ notreal _) split.right
  obtain ⟨u,v,w,d⟩ := p.controls hr
  have tr : mag z' ≤ 9*r := by grind
  have z := magNN z'
  have f := High.totalBudget (by grind) (by grind) z s p1 p2
    (P₀:=q.P.f 0 r) (S₀:=q.S.f 0 r) (V₀:=q.V.f 0 r) (W₀:=q.W.f 0 r) (α:=2^64)
    ⟨u.nn 0 _ z,u.near 0 _ z tr⟩ ⟨v.nn 0 _ z,v.near 0 _ z tr⟩
    ⟨w.nn 0 _ z,w.near 0 _ z tr⟩ ⟨d.nn 0 _ z,d.near 0 _ z tr⟩ (p.jtri _ _ _ _)
  rw [←p.value] at f
  rw [Semiring.pow_add]
  grind

theorem Reference.jSquare (p : Reference q r M) (ht : 0 < t) (h : 16*t^2 ≤ r)
    (s : mag z' ≤ 90*t^2) (split : Cut q t n k) (notreal : z'.im ≠ 0) :
    sqn (Q q t n k z'*mean q z')*t^4 ≤ (2^64*36000*r*90^(n+k)*M)^2 := by
  have l := p.jbound ht h s split notreal
  have v := powWeak (mul_nonneg sq_nonneg (magNN _)) l 2
  rw [Moments.pow_mul_base,magSq] at v
  unfold sqn; grind

#print axioms Reference.jSquare

end Bridge

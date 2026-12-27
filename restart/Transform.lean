import Mixture
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Mixture
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Each ordinary stage contributes z, and the final branch contributes
    a/(r+a). Thus [w₁,...,w_N] evaluates to w₁ z + ... + w_(N-1) z^(N-1)
    + w_N z^(N-1) a/(r+a). -/
def laplace (a r z : R) : List R → R
  | [] => 0
  | w::ws => if ws.isEmpty then a*(r+a)⁻¹*w else z*(w + laplace a r z ws)

theorem laplacePos {a r z : R} (ha : 0 < a) (hr : 0 < r) (hz : 0 < z)
    {ws : List R} (ne : ws ≠ []) (pos : ∀ w ∈ ws, 0 < w) :
    0 < laplace a r z ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    have hw := pos w (by simp)
    rw [laplace]
    split
    · exact mul_pos (mul_pos ha (invPos (by grind))) hw
    · have tail := ih (by grind) (fun x hx => pos x (by simp [hx]))
      exact mul_pos hz (by grind)

theorem serialEval {a r z : R} (ha : 0 < a) (hr : 0 < r) (hz : (2+r)*z = 2)
    (ws : List R) : (r+a)*laplace a r z ws = series a z ws := by
  induction ws with
  | nil => rw [laplace,series]; grind
  | cons w ws ih =>
    rw [laplace,series]
    split
    · have h := Field.inv_mul_cancel (show r+a ≠ 0 by grind)
      grind
    · have h : (r+a)*z = 2-(2-a)*z := by grind
      grind

theorem powPair {x y v : R} (h : x*y=v) (m : Nat) : x^m*y^m=v^m := by
  induction m with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ m ih =>
    rw [Semiring.pow_succ x, Semiring.pow_succ y, Semiring.pow_succ v]
    grind

theorem scaleTerm (m : Nat) {y z r t u : R} (hz : y*z=2) (hy : y=2+r)
    (tu : u*2^m=t) :
    y^(m+3)*((2-z)*z^m*(u*(1-z)^2)) = 2*(1+r)*t*r^2 := by
  have p := powPair hz m
  have q := powPair (show y*(1-z)=r by grind) 2
  have k : y*(2-z)=2*(1+r) := by grind
  have h : y^(m+3)*((2-z)*z^m*(u*(1-z)^2)) =
      (y*(2-z)) * (u*(y^m*z^m)) * (y^2*(1-z)^2) := by
    rw [Semiring.pow_succ y (m+2), Semiring.pow_succ y (m+1), Semiring.pow_succ y m]
    grind
  rw [h,k,p,tu,q]

theorem transformGap (m : Nat) {z r t u a e S : R} (hz : (2+r)*z=2)
    (tu : u*2^m=t)
    (ev : (2-z)*S = 2-(2-a)*z +
        e*(-2*(1-z)^(m+3)+(2-z)*z^m*(u*(1-z)^2))) :
    (2+r)^(m+2)*((r+a)-(1+r)*S) = e*r^2*(r^(m+1)-t*(1+r)) := by
  have p := powPair (show (2+r)*(1-z)=r by grind) (m+3)
  have q := scaleTerm m hz rfl tu
  have k : (2+r)*(2-z)=2*(1+r) := by grind
  have j : (2+r)*(2-(2-a)*z)=2*(r+a) := by grind
  have h : (2+r)^(m+2)*((2+r)*(2-z))*S =
      (2+r)^(m+2)*((2+r)*(2-(2-a)*z)) +
      e*(-2*((2+r)^(m+3)*(1-z)^(m+3)) +
      (2+r)^(m+3)*((2-z)*z^m*(u*(1-z)^2))) := by
    have w := congrArg (fun v => (2+r)^(m+3)*v) ev
    rw [Semiring.pow_succ (2+r) (m+2)] at w ⊢
    grind
  rw [k,j,p,q] at h
  rw [Semiring.pow_succ r (m+2), Semiring.pow_succ r (m+1)] at h
  grind


/-- The restart mean as a function of the success probability in one attempt. -/
def restartMean (r F : R) := (1-F)*(r*F)⁻¹

theorem meanGap {r F a M E D : R} (hr : 0 < r) (hf : 0 < F)
    (mg : M = restartMean r F)
    (sg : D*((r+a)-(1+r)*((r+a)*F)) = r*E) :
    (M-1)*((r+a)*D*F) = E := by
  have ip := Field.inv_mul_cancel (show r*F ≠ 0 by have := mul_pos hr hf; grind)
  have ir := Field.inv_mul_cancel (show r ≠ 0 by grind)
  have law : M*(r*F)=1-F := by rw [mg,restartMean]; grind
  have z : r*((M-1)*((r+a)*D*F))=r*E := by
    have h := congrArg (fun y => (r+a)*D*y) law
    grind
  have k := congrArg (fun y => r⁻¹*y) z
  grind

theorem coeffPos (m : Nat) {a r F : R} (ha : 0 < a) (hr : 0 < r) (hf : 0 < F) :
    0 < (r+a)*(2+r)^(m+2)*F := by
  have p (d : Nat) : 0 < (2+r)^d := by
    induction d with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ d ih => rw [Semiring.pow_succ]; exact mul_pos ih (by grind)
  exact mul_pos (mul_pos (by grind) (p (m+2))) hf

/-- For each order n=m+1 and each control t, one positive normalized
    list works simultaneously at every positive restart rate r.
    Its transform F has A=(r+a)(2+r)^(m+2) F positive, and the restart
    mean satisfies (M-1) A = ε r (r^n - t(1+r)). -/
theorem objective (m : Nat) (t : R) (lo : -1 ≤ t) (hi : t ≤ 1) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    0 < a ∧ ∃ ws : List R, ws.length=m+3 ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 ∧
      ∀ r : R, 0 < r →
        let z := 2*(2+r)⁻¹
        let F := laplace a r z ws
        let A := (r+a)*(2+r)^(m+2)*F
        0 < F ∧ 0 < A ∧ (restartMean r F - 1)*A = e*r*(r^(m+1)-t*(1+r)) := by
  let e : R := ((16:R)^(m+2))⁻¹
  let a : R := 1+(-1:R)^(m+1)*e
  obtain ⟨ap,ws,len,pos,norm,ev⟩ := allOrders m t lo hi
  refine ⟨ap,ws,len,pos,norm,?_⟩
  intro r hr
  let z := 2*(2+r)⁻¹
  have hz : (2+r)*z = 2 := by
    have iv := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
    unfold z; grind
  have zp : 0 < z := mul_pos (by grind) (invPos (by grind))
  have ne : ws ≠ [] := by intro h; rw [h] at len; simp at len
  have fp := laplacePos ap hr zp ne pos
  refine ⟨fp, coeffPos m ap hr fp, meanGap hr fp rfl ?_⟩
  have tu : t*((2:R)^m)⁻¹*2^m=t := by
    have tp := Field.inv_mul_cancel (show (2:R)^m ≠ 0 by have := twoPow (R:=R) m; grind)
    rw [Semiring.mul_assoc,tp,Semiring.mul_one]
  have h := transformGap m hz tu (ev z)
  rw [serialEval ap hr hz ws]
  rw [h]
  grind

#print axioms objective
end Mixture

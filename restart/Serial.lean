import Transform
import Degree
import Bridge

open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree Mixture
namespace Serial
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Synthetic division at -1. The remainder is the value at -1. -/
theorem divide {n : Nat} {p dp : Fn R} (hp : Poly n p dp) :
    ∃ q : Fn R, Fits n q ∧ ∀ t r, p t r = p t (-1) + (1+r)*q t r := by
  induction hp with
  | zero => exact ⟨_,Fits.zero 0,by intros; grind⟩
  | @step n p dp a b hb prev ih =>
    obtain ⟨s,hs,w⟩ := ih
    have f : Fits n p := ⟨_,prev⟩
    refine ⟨_,(f.center hs 1).pad,?_⟩
    intro t r
    have k := w t r
    dsimp only
    grind

theorem denominatorFits (n : Nat) : Fits (n+1) (fun (_ : R) r => (2+r)^n) := by
  induction n with
  | zero =>
    apply Fits.eq ⟨_, Poly.step (1:R) _ (Bdd.const 0) Poly.zero⟩
    intro t r
    dsimp only
    rw [Semiring.pow_zero]
    grind
  | succ n ih =>
    apply (ih.affine (Good.const 2) 1).eq
    intro t r
    dsimp only
    rw [Semiring.pow_succ]
    grind

def num (m : Nat) (a e : R) (t r : R) :=
    (r+a)*(2+r)^(m+2) - r*(e*r*(r^(m+1)-t*(1+r)))

theorem numeratorFits (m : Nat) (a e : R) : Fits (m+4) (num m a e) := by
  have d := (denominatorFits (R:=R) (m+2)).affine (Good.const a) 1
  have b : Fits (m+3) (fun t r => e*r*(r^(m+1)-t*(1+r))) :=
    ⟨_, Bridge.numerator e (n:=m+1) (by omega)⟩
  apply (d.center (b.affine (Good.const 0) 1) 1).eq
  intro t r
  dsimp only [num]
  grind

theorem numeratorZero (m : Nat) (e t : R) :
    num m (1+(-1:R)^(m+1)*e) e t (-1) = 0 := by
  have h (n : Nat) : (1:R)^n = 1 := by
    induction n with
    | zero => rw [Semiring.pow_zero]
    | succ n ih => rw [Semiring.pow_succ,ih]; grind
  unfold num
  rw [show (2:R) + -1 = 1 by grind,h]
  grind

/-- From the positive-rate objective identity recover the polynomial
    numerator of the Laplace transform, including the factor (1+r). -/
theorem recover {a e t r F A : R} (m : Nat) (hr : 0 < r) (hf : 0 < F)
    (ha : A = (r+a)*(2+r)^(m+2)*F)
    (gap : (restartMean r F-1)*A=e*r*(r^(m+1)-t*(1+r))) :
    num m a e t r = (1+r)*A := by
  have ip := Field.inv_mul_cancel (show r*F ≠ 0 by have := mul_pos hr hf; grind)
  have law : restartMean r F*(r*F)=1-F := by rw [restartMean]; grind
  have h := congrArg (fun y => (r+a)*(2+r)^(m+2)*y) law
  unfold num
  rw [← gap, ha]
  grind

theorem qZero {a e : R} (m : Nat) {q : Fn R}
    (ha : 0 < a) (h : ∀ t r, num m a e t r = (1+r)*q t r) (t : R) :
    0 < q t 0 := by
  have b := twoPow (R:=R) (m+2)
  have pos := mul_pos ha (show (0:R)<2^(m+2) by grind)
  have k := h t 0
  rw [num,show (2:R)+0=2 by grind] at k
  grind

theorem serialAt {t e a : R} (m : Nat) {q : Fn R}
    (ha : 0 < a) (he : 0 < e)
    (h : ∀ t r, num m a e t r = (1+r)*q t r)
    (f : R → R) (good : ∀ r, 0 < r → 0 < f r ∧
      (restartMean r (f r)-1)*((r+a)*(2+r)^(m+2)*f r)=e*r*(r^(m+1)-t*(1+r))) :
    ∃ M : R → R, Sharp.Model M (q t) e t (m+1) ∧ M 0 = 1 ∧
      ∀ r : R, 0 < r → M r = restartMean r (f r) := by
  classical
  let M : R → R := fun r => if r=0 then 1 else restartMean r (f r)
  have m0 : M 0 = 1 := by simp [M]
  have mp (r : R) (hr : 0 < r) : M r = restartMean r (f r) := by
    simp [M,show r ≠ 0 by grind]
  have ev (r : R) (hr : 0 < r) : q t r = (r+a)*(2+r)^(m+2)*f r := by
    obtain ⟨fp,g⟩ := good r hr
    have k := recover m hr fp rfl g
    rw [h] at k
    have u := Field.inv_mul_cancel (show 1+r ≠ 0 by grind)
    have v := congrArg (fun y => (1+r)⁻¹*y) k
    grind
  refine ⟨M, ⟨by omega, he, ?_, ?_⟩, m0, mp⟩
  · intro r hr
    by_cases z : r=0
    · rw [z]; exact qZero m ha h t
    have j : 0 < r := by grind
    rw [ev r j]
    exact coeffPos m ha j (good r j).1
  · intro r hr
    by_cases z : r=0
    · rw [z]; grind
    have j : 0 < r := by grind
    rw [ev r j, mp r j, m0]
    have := (good r j).2; grind


theorem prepare (m : Nat) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    0 < e ∧ 0 < a ∧ ∃ q dq : Fn R, Poly (m+4) q dq ∧ 0 < q 0 0 ∧
      ∀ t r, num m a e t r = (1+r)*q t r := by
  let e : R := ((16:R)^(m+2))⁻¹
  let a : R := 1+(-1:R)^(m+1)*e
  have big : 0 < (16:R)^(m+2) := by
    have b := budgetPow (R:=R) m
    have h := mul_pos (show (0:R)<4^(m+2) by have := fourPow (R:=R) (m+2); grind)
      (show (0:R)<4*2^(m+1) by have := twoPow (R:=R) (m+1); grind)
    grind
  obtain ⟨ep,small,_⟩ := epsBound (R:=R) (e:=e) m
    (Field.inv_mul_cancel (show (16:R)^(m+2) ≠ 0 by grind))
  have ap : 0 < a := by
    unfold a
    rcases sign (R:=R) (m+1) with h|h <;> rw [h] <;> grind
  obtain ⟨d,p⟩ := numeratorFits m a e
  obtain ⟨q,⟨dq,hq⟩,eq⟩ := divide p
  have eq' : ∀ t r, num m a e t r = (1+r)*q t r := by
    intro t r
    rw [eq t r,numeratorZero m e t]
    grind
  exact ⟨ep,ap,q,dq,hq,qZero m ap eq' 0,eq'⟩

theorem family (m : Nat) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    ∃ q dq : Fn R, Poly (m+4) q dq ∧ 0 < q 0 0 ∧
      ∀ t : R, -1 ≤ t → t ≤ 1 → ∃ (ws : List R) (M : R → R),
        Sharp.Model M (q t) e t (m+1) ∧ M 0 = 1 ∧ ws.length = m+3 ∧
        (∀ w ∈ ws, 0 < w) ∧ ws.sum=1 ∧
        ∀ r : R, 0 < r → M r = restartMean r (laplace a r (2*(2+r)⁻¹) ws) := by
  obtain ⟨ep,ap,q,dq,hq,q0,eq⟩ := prepare (R:=R) m
  refine ⟨q,dq,hq,q0,?_⟩
  intro t lo hi
  obtain ⟨_,ws,len,pos,norm,good⟩ := objective m t lo hi
  let a : R := 1+(-1:R)^(m+1)*((16:R)^(m+2))⁻¹
  obtain ⟨M,model,m0,mp⟩ := serialAt m (t:=t) ap ep eq
    (fun r => laplace a r (2*(2+r)⁻¹) ws)
    (fun r hr => ⟨(good r hr).1,(good r hr).2.2⟩)
  exact ⟨ws,M,model,m0,len,pos,norm,mp⟩

#print axioms family
end Serial

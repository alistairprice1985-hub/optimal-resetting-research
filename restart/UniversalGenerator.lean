import UniversalBudget
import Transform
open Std Lean.Grind Lean.Grind.OrderedRing Mixture
namespace Universal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {d : Nat} {B C : R} {p q : R → R}

theorem evaluate {Y r z h e v a b : R}
    (hz : (2+r)*z=2)
    (ha : a=1-b*e)
    (hh : (2-z)*h*Y= -b*z*Y-2*(1-z)*v) :
    Y*((r+a)-(1+r)*(1+e*h))=r*(e*v) := by
  have t : z*(Y*((r+a)-(1+r)*(1+e*h)))=z*(r*(e*v)) := by
    have j : z*(1+r)=2-z := by grind
    have k : z*r=2*(1-z) := by grind
    have w : z*(Y*((r+a)-(1+r)*(1+e*h))) =
        z*Y*(a-1)-e*((2-z)*h*Y) := by
      have := congrArg (fun x => x*Y*e*h) j
      grind
    rw [w,hh,ha]
    grind
  have u := congrArg (fun x => (2+r)*x) t
  grind

theorem data (hd : 1 ≤ d) (hp : Norm d 3 p) (hn : p (-1)=(-1:R)^d) :
    let e := eps (R:=R) d
    let a := rate (R:=R) d
    0<e ∧ 0<a ∧ ∃ ws : List R, ws.length=d+1 ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 ∧
    ∀ r z : R, (2+r)*z=2 →
      (2+r)^d*((r+a)-(1+r)*series a z ws)=r*(e*p r) := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨ep,ap,ar,b⟩ := parameters (R:=R) n
    obtain ⟨H,h,j⟩ := perturb hp
    have v := twoPow (R:=R) (n+2)
    have s := firstStep (by grind) ep ap ar h b
    obtain ⟨ws,len,pos,ev,norm⟩ := weights s
    let a := rate (R:=R) (n+1)
    let e := eps (R:=R) (n+1)
    have ea : a=1-p (-1)*e := by
      unfold a rate e
      rw [hn,Semiring.pow_succ (-1:R) (n+1)]
      grind
    have calcEq (r z : R) (hz : (2+r)*z=2) :
        (2+r)^(n+1)*((r+a)-(1+r)*series a z ws)=r*(e*p r) := by
      rw [← ev]
      exact evaluate hz ea (j r z hz)
    refine ⟨ep,ap,ws,len,pos,?_,calcEq⟩
    have atZero := calcEq 0 1 (by grind)
    rw [show (2:R)+0=2 by grind, ← ev,norm] at atZero
    have pow := twoPow (R:=R) (n+1)
    have k := Field.inv_mul_cancel (show (2:R)^(n+1)*a ≠ 0 by
      have := mul_pos (show (0:R)<2^(n+1) by grind) ap
      exact fun hh => absurd hh (show (2:R)^(n+1)*rate (n+1) ≠ 0 by grind))
    change (2:R)^(n+1)*((0+a)-(1+0)*(a*ws.sum))=0*(e*p 0) at atZero
    have w := congrArg (fun y => ((2:R)^(n+1)*a)⁻¹*y) atZero
    grind

theorem generator (hd : 1 ≤ d) (hp : Norm d 3 p) (hn : p (-1)=(-1:R)^d) :
    let e := eps (R:=R) d
    let a := rate (R:=R) d
    0<e ∧ 0<a ∧ ∃ ws : List R, ws.length=d+1 ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 ∧
    ∀ r : R, 0<r →
      let F := laplace a r (2*(2+r)⁻¹) ws
      let A := (r+a)*(2+r)^d*F
      0<F ∧ 0<A ∧ (restartMean r F-1)*A=e*p r := by
  obtain ⟨ep,ap,ws,len,pos,norm,ev⟩ := data hd hp hn
  refine ⟨ep,ap,ws,len,pos,norm,?_⟩
  intro r hr
  let z := 2*(2+r)⁻¹
  have hz : (2+r)*z=2 := by
    have := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
    unfold z; grind
  have zp : 0 < z := mul_pos (by grind) (invPos (by grind))
  have ne : ws ≠ [] := by intro h; rw [h] at len; simp at len
  have fp := laplacePos ap hr zp ne pos
  have pp (n : Nat) : 0 < (2+r)^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih (by grind)
  refine ⟨fp,mul_pos (mul_pos (by grind) (pp d)) fp,meanGap hr fp rfl ?_⟩
  rw [serialEval ap hr hz ws]
  exact ev r z hz

#print axioms generator
end Universal

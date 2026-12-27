import Transform
import Mean
import Serial
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree Mixture
namespace Delay
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem hZero (m : Nat) : H m (0:R) = -1 := by
  induction m with
  | zero => rw [H]; grind
  | succ m ih => rw [H,ih]; grind

def law (m : Nat) (a h : R) (ws : List R) :=
  ∀ z : R, z*(series a z ws-a) = 2*h*(1-z)*(1+H m z)

theorem serial (m : Nat) :
    ∃ (a h : R) (ws : List R), 0 < a ∧ a < 2 ∧ 0 < h ∧ 2*h < 1 ∧
      (1-h)*(a-1) = -h*(-1:R)^m ∧ ws.length = m+2 ∧
      (∀ w ∈ ws, 0 < w) ∧ ws.sum=1 ∧ law m a h ws := by
  let e := ((16:R)^(m+2))⁻¹
  have he := Field.inv_mul_cancel (a:=(16:R)^(m+2)) (by
    have b := budgetPow (R:=R) m
    have h := mul_pos (show (0:R)<4^(m+2) by have := fourPow (R:=R) (m+2); grind)
      (show (0:R)<4*2^(m+1) by have := twoPow (R:=R) (m+1); grind)
    grind)
  obtain ⟨ep,small,budget⟩ := epsBound m (e:=e) he
  let a := 1-e*(-1:R)^m
  let h := e*(1+e)⁻¹
  have hs : h*(1+e)=e := by
    have := Field.inv_mul_cancel (show 1+e ≠ 0 by grind)
    unfold h
    grind
  have hp : 0 < h := mul_pos ep (invPos (by grind))
  have hlt : h < e := by have := mul_pos hp ep; grind
  have a0 : 2 ≤ 3*a ∧ 3*a ≤ 4 := by
    rcases sign (R:=R) m with f|f <;> unfold a <;> rw [f] <;> grind
  obtain ⟨x,q,_,_,hq,ev⟩ := hBound (R:=R) m
  have x0 : x = -1 := by have := ev 0; rw [hZero] at this; grind
  have p := twoPow (R:=R) m
  have b := diffB (by grind) hq
  have cost : 4^(m+1)*(2*h*((3*2^m-1)+(3*2^m-1))) < a := by
    rw [Semiring.pow_succ (4:R) (m+1),Semiring.pow_succ (2:R) m] at budget
    have y := fourPow (R:=R) (m+1)
    have u := mul_pos (show (0:R)<4^(m+1) by grind) hp
    have v := mul_lt_mul_of_pos_right hlt (mul_pos (show (0:R)<4^(m+1) by grind)
      (show (0:R)<2^m by grind))
    grind
  have ap : 0 < a := by grind
  obtain ⟨ws,len,pos,eq,norm⟩ := weights (realize (by grind) (by grind) ap (by grind) b cost)
  refine ⟨a,h,ws,ap,by grind,hp,by grind,?_,len,pos,?_,?_⟩
  · unfold a; grind
  · have := Field.inv_mul_cancel (show a ≠ 0 by grind)
    grind
  · intro z
    rw [←eq]
    have := ev z
    grind
#print axioms serial

variable {a h : R} {ws : List R} {m : Nat}
theorem cleared (l : law m a h ws) (z : R) :
    z*(2-z)*(series a z ws-a) =
      2*h*(1-z)*((2-z)+(-1:R)^m*z-2*(1-z)^(m+2)) := by
  have e := congrArg (fun x => (2-z)*x) (l z)
  rw [show (2-z)+(-1:R)^m*z-2*(1-z)^(m+2) = (2-z)*(1+H m z) by
    have := identity m z; grind]
  grind

theorem mean (ha : 0 < a) (eq : (1-h)*(a-1) = -h*(-1:R)^m)
    (norm : ws.sum=1) (l : law m a h ws) : duration a ws = 1-h := by
  obtain ⟨w,b,j⟩ := jet a ha ws
  let d := 2*a*duration a ws-2
  have v := b.add ((Bdd.rate.neg.mul (Bdd.const d)).add ((Bdd.rate.pow 2).mul b).neg)
  have s := (Bdd.const (2*h)).mul ((Bdd.const ((-1:R)^m-1)).add
       ((Bdd.const 2).mul (Bdd.rate.neg.pow (m+1))))
  have hz : d+2*h*(1+(-1:R)^m) = 0 := by
    apply fermat (t:=(0:R)) (by grind) zero_le_one (zero_lt_one (R:=R)) (v.add s)
    intro x _ _
    have c := cleared l (1+x)
    rw [j,norm,show 1-(1+x) = -x by grind,Semiring.pow_succ _ (m+1)] at c
    unfold d
    grind
  unfold d at hz
  have aux : 2*a*duration a ws = 2*a*(1-h) := by grind
  have := congrArg (fun z => a⁻¹*z) aux
  have := Field.inv_mul_cancel (show a ≠ 0 by grind)
  grind

def D (m : Nat) (a r : R) := (r+a)*(2+r)^(m+1)
def G (m : Nat) (a h r : R) := (1+h*r)*D m a r - h*r*r^(m+2)
def W (m : Nat) (a h r : R) := (1-h)*D m a r + h*r^(m+2)

theorem eval (ha : 0 < a) (eq : (1-h)*(a-1) = -h*(-1:R)^m) (l : law m a h ws)
    {r z : R} (hr : 0 < r) (hz : (2+r)*z=2) :
    G m a h r = (1+r)*D m a r*laplace a r z ws := by
  let S := series a z ws
  have s : 2*(1+r)*(S-a) =
      h*r*(2*(1+r)+(-1:R)^m*2-2*(2+r)*(1-z)^(m+2)) := by
    have u := congrArg (fun x => (2+r)*(2+r)*x) (cleared l z)
    have c : (2+r)*z*((2+r)*(2-z))*(S-a) =
        2*h*((2+r)*(1-z))*((2+r)*(2-z)+(-1:R)^m*((2+r)*z)-2*(2+r)*(1-z)^(m+2)) := by
      unfold S
      grind
    rw [hz,show (2+r)*(2-z)=2*(1+r) by grind,show (2+r)*(1-z)=r by grind] at c
    grind
  have p := powPair (show (2+r)*(1-z)=r by grind) (m+2)
  have g : (2+r)^(m+1)*((1+h*r)*(r+a)-(1+r)*S)=h*r*r^(m+2) := by
    rw [←p,Semiring.pow_succ (2+r) (m+1)]
    have w := congrArg (fun x => (2+r)^(m+1)*x) s
    have v := congrArg (fun x => (2+r)^(m+1)*r*x) eq
    grind
  have u : (r+a)*laplace a r z ws = S := serialEval ha hr hz ws
  unfold G D
  grind
#print axioms mean
#print axioms eval

def P (m : Nat) (a h t r : R) := h*r^(m+2)*(1+r)-t*r*W m a h r

noncomputable def paidMean (a h : R) (ws : List R) (t r : R) : R := by
  classical
  exact if r=0 then duration a ws else
    (1+(h-t)*r)*restartMean r (laplace a r (2*(2+r)⁻¹) ws)

theorem objective (ha : 0 < a) (eq : (1-h)*(a-1) = -h*(-1:R)^m)
    (norm : ws.sum=1) (pos : ∀ w ∈ ws, 0 < w) (l : law m a h ws)
    (t r : R) (hr : 0 ≤ r) :
    G m a h r*(paidMean a h ws t r-paidMean a h ws t 0) = P m a h t r := by
  classical
  by_cases z : r=0
  · subst r; rw [P,Semiring.pow_succ]; grind
  have hp : 0 < r := by grind
  let F := laplace a r (2*(2+r)⁻¹) ws
  have hz : (2+r)*(2*(2+r)⁻¹)=2 := by
    have := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
    grind
  have k : G m a h r = (1+r)*D m a r*F := eval ha eq l hp hz
  have fp : 0 < F := laplacePos ha hp (mul_pos (by grind) (invPos (by grind)))
    (by intro e; rw [e,List.sum_nil] at norm; grind) pos
  have fi := Field.inv_mul_cancel (show r*F ≠ 0 by have := mul_pos hp fp; grind)
  have lawF : restartMean r F*(r*F)=1-F := by rw [restartMean]; grind
  have ri := Field.inv_mul_cancel z
  have v : r*(G m a h r*restartMean r F) = r*W m a h r := by
    calc
      _ = (1+r)*D m a r*(restartMean r F*(r*F)) := by rw [k]; grind
      _ = (1+r)*D m a r-G m a h r := by rw [lawF,k]; grind
      _ = _ := by unfold G W; grind
  have w : G m a h r*restartMean r F = W m a h r := by
    have := congrArg (fun y => r⁻¹*y) v
    grind
  have b : paidMean a h ws t 0 = 1-h := by simp [paidMean,mean ha eq norm l]
  have c : paidMean a h ws t r = (1+(h-t)*r)*restartMean r F := by simp [paidMean,z,F]
  rw [b,c,P]
  rw [show G m a h r * ((1+(h-t)*r)*restartMean r F-(1-h)) =
    (1+(h-t)*r)*(G m a h r*restartMean r F)-(1-h)*G m a h r by grind,w]
  unfold G W
  grind
#print axioms objective
end Delay

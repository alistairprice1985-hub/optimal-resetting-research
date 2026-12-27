import RealContactFixed
import DepthCrop
noncomputable section
namespace RealRestart.Contacts
open Optical.Taper Prism.JunctionLink Arbor Set Filter Topology
open scoped ContDiff
variable {K b c L₁ L₂ r t B x y z a d : ℝ} {f w v w₀ : ℝ→ℝ}
variable {j k n m:ℕ} {s:List ℝ}
set_option maxHeartbeats 1400000

open Optical.Taper.Fixed Switches.Brownian Junction
variable {X Y:ℝ}


/-- A menu of intervals, indexed by the requested total multiplicity. -/
def OrderMenus (b c K L₁ L₂:ℝ) :=
  need K L₁ L₂ (b*c) ≤ 10^212 ∨
    ∃ M:ℕ,1≤M ∧ need K L₁ L₂ (b*c)≤10^212*(M:ℝ)^4 ∧
      ∀m:ℕ,1≤m → m≤M → OrderedRange b c K L₁ L₂ m

section
variable [Bridge.Euclidean ℝ]

theorem shortOrderMenus
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤2) : OrderMenus b c K L₁ L₂:=by
  obtain ⟨X,Y,xp,x1,xl,yr,xy,yx,t⟩:=
    effective kp (mul_pos bp cp) (bcCap bp cp unit) l r sm
  let A:=K*(b*c)^2*X*Y^2/10^50
  by_cases small:A≤10^160
  · left;unfold A at small;linarith
  obtain ⟨m,i,_,ub,lb⟩:=Harvest.choice complete (lt_of_not_ge small)
  unfold A at ub lb
  have paid:need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4:=by
    linarith [show 0≤(m:ℝ)^4 by positivity]
  have cash:10^120*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*X*Y^2:=by
    push_cast
    linarith [show 0≤(m:ℝ)^4 by positivity]
  right
  refine ⟨m,i,paid,?_⟩
  intro n p q
  have fee : 10^120*((2*n:ℕ):ℝ)^4≤K*(b*c)^2*X*Y^2:=by
    apply le_trans _ cash
    gcongr
  have size:2≤2*n:=by omega
  rcases le_total L₁ L₂ with h|h
  · rw [min_eq_left h] at xl
    rw [max_eq_right h] at yr
    have f:=shortFrame exponential bp cp unit false xp x1 xl yr xy yx size fee
    exact contactsFromFrame complete exponential (endProduction ℝ) kp cp unit f rfl p
  rw [min_eq_right h] at xl
  rw [max_eq_left h] at yr
  have f:=shortFrame exponential bp cp unit true xp x1 xl yr xy yx size fee
  exact contactsFromFrame complete exponential (endProduction ℝ) kp cp unit f rfl p

theorem longOrderMenus
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:2≤L₁) (r:2≤L₂) :
    OrderMenus b c K L₁ L₂:=by
  rcases le_total (K*(b*c)^4) 1 with small|big
  · left
    exact (smallNeed kp (mul_pos bp cp) (by linarith) (by linarith) small).trans (by norm_num)
  obtain ⟨i,k,a,u,v,w⟩:=longLog kp l r (mul_pos bp cp) (bcCap bp cp unit) big
  by_cases small:K*(b*c)^2*(1/2)^2*(1+(k:ℝ))^2≤10^160
  · left;linarith
  obtain ⟨M,p,pay,doIt⟩:=Depth.crop complete exponential i l r (b:=1/2) (k:=k)
    (Or.inr ⟨by norm_num,a,u,v⟩) (lt_of_not_ge small)
  have Kpos:0<K:=by linarith
  right
  refine ⟨M,p,?_,?_⟩
  · linarith [show 0≤(M:ℝ)^4 by positivity]
  intro m j q
  obtain ⟨H,low,hi,span,l₁,l₂,cash⟩:=doIt m j q
  have cap:10^76*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*H^2:=by
    linarith [show 0≤K*(b*c)^2*H^2 by positivity]
  have f:=longFrame exponential bp cp unit kp (show 2≤2*m by omega) low hi span l₁ l₂ cap
  exact contactsFromFrame complete exponential (endProduction ℝ) kp cp unit f rfl j

theorem fullOrderMenus
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    OrderMenus b c K L₁ L₂:=by
  rcases le_total (min L₁ L₂) 2 with h|h
  · exact shortOrderMenus kp bp cp unit l r h
  exact longOrderMenus kp bp cp unit (le_min_iff.mp h).1 (le_min_iff.mp h).2


end

theorem orderedBudget (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (big:10^54<(b*c)^3*psi K L₁ L₂) :
    ∃m:ℕ,1≤m ∧ (b*c)^3*psi K L₁ L₂≤10^54*(m:ℝ) ∧
      ∀n:ℕ,1≤n → n≤m → OrderedRange b c K L₁ L₂ n:=by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  have u:=mul_le_mul_of_nonneg_left (psiCompare kp bp cp unit l r).1
    (show 0≤(b*c)^3 by positivity)
  rcases fullOrderMenus kp bp cp unit l r with h|⟨m,i,j,q⟩
  · have f:=u.trans (scoreBound kp bp cp unit l r (m:=1) le_rfl (by simpa using h))
    simp only [Nat.cast_one,mul_one] at f
    exact False.elim (not_le.mpr big f)
  exact ⟨m,i,u.trans (scoreBound kp bp cp unit l r i j),q⟩
#print axioms orderedBudget

end RealRestart.Contacts


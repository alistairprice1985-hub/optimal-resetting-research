import FixedPosition
import SharpFrame

noncomputable section
namespace RealRestart.Contacts
open Optical.Taper Prism.JunctionLink Arbor Set Filter Topology
open scoped ContDiff
variable {K b c L₁ L₂ r t B x y z a d : ℝ} {f w v w₀ : ℝ→ℝ}
variable {j k n m:ℕ} {s:List ℝ}
set_option maxHeartbeats 1400000

open Optical.Taper.Fixed Switches.Brownian Junction
variable {X Y:ℝ}

def OrderedRange (b c K L₁ L₂:ℝ) (m:ℕ) :=
  ∃ x y Z B t, 0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 0<t ∧ 2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
    ∀ qs : List ℝ,qs.length=m → (∀ r∈qs,x<r ∧ r<y) →
      ∀ mode : Boundary.Design ℝ, Fixed.Assigned mode complete b c L₁ L₂ K Z B t x y qs

def OrderedOffer (b c K L₁ L₂:ℝ) :=
  need K L₁ L₂ (b*c) ≤ 10^212 ∨
    ∃ m:ℕ,1≤m ∧ need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4 ∧ OrderedRange b c K L₁ L₂ m


section
variable [Bridge.Euclidean ℝ]

theorem orderedAfford (kp:1≤K) (cp:0<c) (unit:b+c=1)
    {rev:Bool} (f:Frame Switches.Brownian.exp rev (2*m) b c L₁ L₂ K) (i:1≤m)
    (paid:need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4) :
    OrderedOffer b c K L₁ L₂:=by
  exact Or.inr ⟨m,i,paid,contactsFromFrame complete exponential (endProduction ℝ)
    kp cp unit f rfl i⟩

theorem shortOrderedOffer
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤2) : OrderedOffer b c K L₁ L₂:=by
  obtain ⟨X,Y,xp,x1,xl,yr,xy,yx,t⟩:=
    effective kp (mul_pos bp cp) (bcCap bp cp unit) l r sm
  let A:=K*(b*c)^2*X*Y^2/10^50
  by_cases small:A≤10^160
  · left;unfold A at small;linarith
  obtain ⟨m,i,_,ub,lb⟩:=Harvest.choice complete (lt_of_not_ge small)
  unfold A at ub lb
  have dim:2≤2*m:=by omega
  have paid:need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4:=by
    linarith [show 0≤(m:ℝ)^4 by positivity]
  have cash:10^120*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*X*Y^2:=by
    push_cast
    linarith [show 0≤(m:ℝ)^4 by positivity]
  rcases le_total L₁ L₂ with h|h
  · rw [min_eq_left h] at xl
    rw [max_eq_right h] at yr
    exact orderedAfford kp cp unit (shortFrame exponential bp cp unit false xp x1 xl yr xy yx dim cash) i paid
  rw [min_eq_right h] at xl
  rw [max_eq_left h] at yr
  exact orderedAfford kp cp unit (shortFrame exponential bp cp unit true xp x1 xl yr xy yx dim cash) i paid

theorem longOrderedOffer
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:2≤L₁) (r:2≤L₂) :
    OrderedOffer b c K L₁ L₂:=by
  rcases le_total (K*(b*c)^4) 1 with small|big
  · left
    exact (smallNeed kp (mul_pos bp cp) (by linarith) (by linarith) small).trans (by norm_num)
  obtain ⟨i,k,a,u,v,w⟩:=longLog kp l r (mul_pos bp cp) (bcCap bp cp unit) big
  rcases harvest complete exponential k (by norm_num:(0:ℝ)<1/2) (by norm_num)
      i l r (Or.inr ⟨by norm_num,a,u,v⟩) with small|⟨m,H,j,low,hi,span,l₁,l₂,cash,pay⟩
  · left;linarith
  have Kpos:0<K:=by linarith
  have cap:10^76*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*H^2:=by
    linarith [show 0≤K*(b*c)^2*H^2 by positivity]
  have f:=longFrame exponential bp cp unit kp (show 2≤2*m by omega) low hi span l₁ l₂ cap
  exact orderedAfford kp cp unit f j (by linarith [show 0≤(m:ℝ)^4 by positivity])

theorem fullOrderedOffer
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    OrderedOffer b c K L₁ L₂:=by
  rcases le_total (min L₁ L₂) 2 with h|h
  · exact shortOrderedOffer kp bp cp unit l r h
  exact longOrderedOffer kp bp cp unit (le_min_iff.mp h).1 (le_min_iff.mp h).2


end

theorem fixedOrdered (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (big:10^54<(b*c)^3*psi K L₁ L₂) :
    ∃m:ℕ,1≤m ∧ (b*c)^3*psi K L₁ L₂≤10^54*(m:ℝ) ∧ OrderedRange b c K L₁ L₂ m:=by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  have u:=mul_le_mul_of_nonneg_left (psiCompare kp bp cp unit l r).1
    (show 0≤(b*c)^3 by positivity)
  rcases fullOrderedOffer kp bp cp unit l r with h|⟨m,i,j,q⟩
  · have f:=u.trans (scoreBound kp bp cp unit l r (m:=1) le_rfl (by simpa using h))
    simp only [Nat.cast_one,mul_one] at f
    exact False.elim (not_le.mpr big f)
  exact ⟨m,i,u.trans (scoreBound kp bp cp unit l r i j),q⟩
#print axioms fixedOrdered

end RealRestart.Contacts

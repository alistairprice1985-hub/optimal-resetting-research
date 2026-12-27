import PositionCapWeight

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


open Junction Optical.Taper.Fixed Switches.Brownian
variable {m : ℕ} {w₀ H X Y : ℝ}

/-- Stop the fixed-position existence argument at its frame, retaining
    an upper bound on the dimension as well as the lower bound. -/
def Provision (K b c L₁ L₂:ℝ) :=
  let T:=(limitingWeight b c L₁ L₂)^12*(fixedScale K b c L₁ L₂-1)^4
  T≤10^212 ∨ ∃m:ℕ, 1≤m ∧ T≤10^212*(m:ℝ)^4 ∧
    ((2*m:ℕ):ℝ)≤allowance K b c L₁ L₂ ∧
    ∃rev:Bool, Frame Switches.Brownian.exp rev (2*m) b c L₁ L₂ K

theorem shortBuild (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (dim:2≤n) (cash:10^120*(n:ℝ)^4≤allowance K b c L₁ L₂) :
    ∃rev:Bool,Frame Switches.Brownian.exp rev n b c L₁ L₂ K:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨xp,x1,xl,yr,xy,yx⟩:=sides bp l r
  have w:=mul_le_of_le_one_right bp.le (show c≤1 by linarith)
  have xx:=(mul_le_mul_of_nonneg_right w xp.le).trans xl
  have yy:=(mul_le_mul_of_nonneg_right w (xp.le.trans xy)).trans yr
  rcases le_total L₁ L₂ with h|h
  · rw [min_eq_left h] at xl
    rw [max_eq_right h] at yy
    exact ⟨false,rescaledFrame (L₁:=L₁) (L₂:=L₂) exponential bp cp unit false
      xp x1 xl yy xy yx dim cash⟩
  rw [min_eq_right h] at xx
  rw [max_eq_left h] at yr
  exact ⟨true,rescaledFrame (L₁:=L₁) (L₂:=L₂) exponential bp cp unit true
    xp x1 xx yr xy yx dim cash⟩

theorem provisionShort (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤2) : Provision K b c L₁ L₂:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have cost:=allowance_bound kp bp cp unit l r sm
  by_cases small:allowance K b c L₁ L₂/10^50≤10^160
  · left
    linarith only [small,cost]
  obtain ⟨m,i,_,ub,lb⟩:=Harvest.choice complete (lt_of_not_ge small)
  have dim:2≤2*m:=by omega
  have cash:10^120*((2*m:ℕ):ℝ)^4≤allowance K b c L₁ L₂:=by
    push_cast
    linarith only [lb,show 0≤(m:ℝ)^4 by positivity]
  refine .inr ⟨m,i,?_,?_,shortBuild bp cp unit l r dim cash⟩
  · linarith only [cost,ub,show 0≤(m:ℝ)^4 by positivity]
  have p:1≤((2*m:ℕ):ℝ):=by exact_mod_cast (show 1≤2*m by omega)
  have q:((2*m:ℕ):ℝ)≤((2*m:ℕ):ℝ)^4:=by
    simpa using pow_le_pow_right₀ p (show 1≤(4:ℕ) by decide)
  linarith only [q,cash,p]

theorem longDimension (kp:1≤K) (dim:2≤n) (low:1≤H) (hi:H^3≤(n:ℝ))
    (cap:10^76*(n:ℝ)^4≤K*(b*c)^2*H^2) :
    (n:ℝ)≤K*(b*c)^2:=by
  have k:=zero_lt_one.trans_le kp
  have p:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have t:H^2≤(n:ℝ):=le_trans (pow_le_pow_right₀ low (by decide : 2≤(3:ℕ))) hi
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le p)).mp
  have u:(n:ℝ)^2≤(n:ℝ)^4:=pow_le_pow_right₀ p (by decide)
  calc
    _≤10^76*(n:ℝ)^4:=by linarith only [u,sq_nonneg (n:ℝ)]
    _≤_:=cap
    _≤_:=mul_le_mul_of_nonneg_left t (by positivity)

theorem provisionLong (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:2≤L₁) (r:2≤L₂) : Provision K b c L₁ L₂:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have l₀:0<L₁:=by linarith
  have r₀:0<L₂:=by linarith
  have b₀:b<min L₁ L₂:=lt_min (by linarith) (by linarith)
  have z:(limitingWeight b c L₁ L₂)^12*(fixedScale K b c L₁ L₂-1)^4=
      need K L₁ L₂ (b*c):=by
    rw [limitingWeight,if_neg (not_le.mpr b₀),fixedPower kp bp cp l₀ r₀]
    rfl
  simp only [Provision,z]
  rcases le_total (K*(b*c)^4) 1 with small|big
  · left
    exact (smallNeed kp (mul_pos bp cp) l₀ r₀ small).trans (by norm_num)
  obtain ⟨i,k,a,u,v,w⟩:=longLog kp l r (mul_pos bp cp) (bcCap bp cp unit) big
  rcases harvest complete exponential k (by norm_num:(0:ℝ)<1/2) (by norm_num)
      i l r (Or.inr ⟨by norm_num,a,u,v⟩) with small|⟨m,H,j,low,hi,span,l₁,l₂,cash,pay⟩
  · left;linarith only [w,small]
  have Kpos:0<K:=by linarith
  have dim:2≤2*m:=by omega
  have cap:10^76*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*H^2:=by
    linarith only [cash,show 0≤K*(b*c)^2*H^2 by positivity]
  have f:=longFrame exponential bp cp unit kp dim low hi span l₁ l₂ cap
  refine .inr ⟨m,j,?_,?_,false,f⟩
  · linarith only [w,pay,show 0≤(m:ℝ)^4 by positivity]
  rw [allowance_long bp cp b₀.le]
  exact longDimension kp dim low hi cap

theorem provision (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) : Provision K b c L₁ L₂:=by
  rcases le_total (min L₁ L₂) 2 with h|h
  · exact provisionShort kp bp cp unit l r h
  exact provisionLong kp bp cp unit (le_min_iff.mp h).1 (le_min_iff.mp h).2

#print axioms provision
end RealRestart.Spacing.PositionCap

import FixedTally

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}

/-- K = X⁻³. Increasing the prescribed number reduces both lengths. -/
theorem chooseScale (p:0<z) (s:z≤1) (N:ℕ) :
    ∃ K X:ℝ,1≤K ∧ 0<X ∧ X≤1 ∧ K*X^3=1 ∧ 10^96*X<z^4 ∧
      10^210<K*z^2*X^2 ∧ 10^138*(N:ℝ)^4<K*z^2*X^2:=by
  let A:ℝ:=10^211+10^138*(N:ℝ)^4
  have a:10^210<A:=by
    unfold A
    linarith [show 0≤(N:ℝ)^4 by positivity]
  have b:10^138*(N:ℝ)^4<A:=by unfold A;linarith
  have c:10^96<A:=by linarith
  have ap:0<A:=by linarith
  let X:=z^4/A
  have xp:0<X:=by unfold X;positivity
  have x1:X≤1:=(div_le_one ap).mpr (by linarith [show z^4≤1 from pow_le_one₀ p.le s])
  have t:X*A=z^4:=div_mul_cancel₀ _ ap.ne'
  have j:z^4≤z^2:=pow_le_pow_of_le_one p.le s (by decide)
  let K:=1/X^3
  have zero:0<X^3:=by positivity
  have kp:1≤K:=(le_div_iff₀ zero).mpr (by simpa using show X^3≤1 from pow_le_one₀ xp.le x1)
  have i:K*X^3=1:=div_mul_cancel₀ _ zero.ne'
  have pay:A≤K*z^2*X^2:=by
    apply (mul_le_mul_iff_right₀ xp).mp
    rw [show X*(K*z^2*X^2)=K*X^3*z^2 by ring,i,one_mul,t]
    exact j
  exact ⟨K,X,kp,xp,x1,i,by linarith [mul_lt_mul_of_pos_left c xp],
    a.trans_le pay,b.trans_le pay⟩

#print axioms chooseScale

end Junction
end RealRestart

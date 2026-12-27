import FixedLocalWells
import LocalDepthStart

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}
def DeepZeroDesign (b c K X:ℝ) (m:ℕ):=
  ∃ x y Z B t, 0<x ∧ x<y ∧ 0<Z ∧ Z≤1 ∧ 0<B ∧ 0<t ∧ K*(b*c)^2≤10^42*B ∧
    B*X^2=64*10^96*((2*m:ℕ):ℝ)^4 ∧ 2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
    ∀ qs:List ℝ,qs.length=m → (∀r∈qs,x<r ∧ r<y) →
      ∀mode:Boundary.Design ℝ,DeepZero mode complete b c X K Z B t x y qs

theorem deepZeroDesign (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (xp:0<X) (x1:X≤1) (low:10^96*X<(b*c)^4)
    (big:10^210<K*(b*c)^2*X^2) :
    ∃ m:ℕ,1≤m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧ DeepZeroDesign b c K X m:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨m,i,_,ub,lb⟩:=Harvest.choice complete
    (show 10^160<K*(b*c)^2*X^2/10^50 by linarith)
  have u:0≤(m:ℝ)^4:=by positivity
  have h:10^120*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*X^2:=by
    push_cast;linarith
  have f:=localFrame Switches.Brownian.exponential bp cp unit xp x1 (le_refl X) (le_refl X)
    (show 2≤2*m by omega) h
  obtain ⟨x,y,Z,B,t,px,xy,zp,zq,bp,tp,cost,width,make⟩:=
    zeroIntervalDepth complete Switches.Brownian.exponential kp cp unit low
      (enoughMass kp bp cp unit xp x1 big) f rfl i
  have price:K*(b*c)^2≤10^42*B:=by
    apply (mul_le_mul_iff_left₀ (show 0<X^2 by positivity)).mp
    push_cast at cost
    linarith
  exact ⟨m,i,by linarith,x,y,Z,B,t,px,xy,zp,zq,bp,tp,price,cost,width,fun q l p=>make q l p price⟩

#print axioms deepZeroDesign

end Junction
end RealRestart


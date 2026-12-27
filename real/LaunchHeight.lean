import LaunchBeneficial
import HeightMass

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Short.RI Short.Vol Filter Topology
variable {π:Observations c b d e} {Z:ℝ→Records (Space c b d e)→Space c b d e}
variable {s:ℕ→ℝ}

/-- Upper bound after a positive, nonascending reference rate of bounded height.
    Only the excess over the bare path at zero is charged to H. -/
theorem laterHeight {H:ℝ} (a:Runs g π Z) (bp:0<b)
    (dp:0<d) (ep:0<e) (du:d≤1) (eu:e≤1)
    (high:reported g π Z 0≤I (I w) 1+H)
    (rates:StationaryList (reported g π Z) n s)
    (rp:0<r) (edge:∀i,i<n → r≤s i)
    (asc:deriv (reported g π Z) r≤0)
    (low:reported g π Z r≤I (I w) 1+H):
    b*c*(n:ℝ)^4≤10^40*(b*c+H*d*e):=by
  have ev (x:ℝ) (p:0<x):reported g π Z =ᶠ[𝓝 x] physicalMean g complete:=
    eventuallyEq_of_mem (Ici_mem_nhds p) a.eq
  have sol:=RealRestart.canonical g
  have lst:StationaryList (physicalMean g complete) n s:=by
    refine ⟨rates.1,rates.2.1,?_⟩
    intro i j ij jn eq
    rw [←(ev _ (rates.1 i (ij.trans_lt jn))).iteratedDeriv_eq]
    exact rates.2.2 _ _ ij jn eq
  have u:=meanDerivatives g 1 r rp
  rw [iteratedDeriv_one] at u
  rw [(ev _ rp).deriv_eq,u] at asc
  rw [a.eq rp.le,sol.positive r rp] at low
  rw [a.eq (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl),sol.origin] at high
  apply Prism.Horizon.Height.afterLow complete g (mul_pos bp g.lengths.2.1) dp ep du eu
    _ (fromList g lst) rp edge _ low
  · linarith
  norm_num at asc
  exact asc

#print axioms laterHeight

end RealRestart.Launch

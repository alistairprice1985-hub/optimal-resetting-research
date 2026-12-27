import TailPeak
import LaunchComparisons

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Optical.Taper Filter Topology
variable {lengths:ℝ→ℝ→Prop}

theorem winRates : Relevant Winners:=by
  rintro f h a n ⟨qs,l,i,j⟩
  refine ⟨qs,l,i,?_⟩
  intro r k
  obtain ⟨⟨p,u,_,z⟩,w⟩:=j _ k
  have e:f =ᶠ[𝓝 r] h:=eventuallyEq_of_mem (Ici_mem_nhds p) a
  have eq:f r=h r:=a p.le
  have q:IsLocalMin h r:=by
    filter_upwards [u,e] with x b v
    change h r≤h x
    rw [←eq,←v]
    exact b
  refine ⟨⟨p,q,q.deriv_eq_zero,?_⟩,?_⟩
  · filter_upwards [z,e] with x b v
    rw [←eq,←v];exact b
  rw [←eq,←a (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl)];exact w

theorem laterRates : Relevant TailRates:=by
  rintro f h a n ⟨s,⟨p,l,t⟩,u⟩
  refine ⟨s,⟨p,l,?_⟩,?_⟩
  · intro i j ij jk x
    have e:f =ᶠ[𝓝 (s i)] h:=eventuallyEq_of_mem (Ici_mem_nhds (p i (ij.trans_lt jk))) a
    rw [←e.iteratedDeriv_eq]
    exact t _ _ ij jk x
  intro i j
  obtain ⟨r,k,w,e⟩:=u i j
  exact ⟨r,k,w,(a k.le).symm.trans_le (e.trans_eq (a (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl)))⟩

/-- Exact lengths or caps. The first maximum counts distinct strict
minima giving an improvement. The second counts all stationary orders
at or after a positive rate that is at least as good as zero. -/
theorem beneficial (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (full:lengths L₁ L₂) (caps:∀d e,lengths d e → d≤L₁ ∧ e≤L₂):
    ∃m n:ℕ,Largest (At K b c lengths Winners) m ∧
      Largest (At K b c lengths TailRates) n ∧ m≤n ∧
      (b*c)^3*psi K L₁ L₂≤10^54*(1+(m:ℝ)) ∧
      (b*c)^(1/4:ℝ)*(n:ℝ)≤10^22*psi K L₁ L₂ ∧
      (1≤2*c → min L₁ L₂≤b →
        front K b L₁ L₂≤10^212*(1+(m:ℝ))^4 ∧
        (n:ℝ)^4≤10^88*(1+front K b L₁ L₂)):=by
  rw [atSite winRates,atSite laterRates]
  exact tailPeak kp bp cp unit l r full caps

#print axioms beneficial

end RealRestart.Launch

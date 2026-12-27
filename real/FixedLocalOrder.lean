import FixedLocalLists
import FixedLocalAttain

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

def LocalLaw (K b c L₁ L₂:ℝ) (P:ℕ→Prop) :=
  ∃n:ℕ,Largest P n ∧ (b*c)^3*Phi K L₁ L₂≤10^54*(1+(n:ℝ)) ∧ (n:ℝ)≤10^21*Phi K L₁ L₂

theorem localPeak (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    {P:ℕ→Prop} (low:∀n,StrictFixed b c K L₁ L₂ n → P n)
    (high:∀n,P n → (n:ℝ)≤10^21*Phi K L₁ L₂) :
    LocalLaw K b c L₁ L₂ P:=by
  obtain ⟨m,h,p⟩:=attainLocal kp bp cp unit l r
  obtain ⟨n,g,q⟩:=peak ⟨m,low _ h⟩ high
  have u:(m:ℝ)≤n:=Nat.cast_le.mpr (g.2 _ (low _ h))
  exact ⟨n,g,by linarith,q⟩

/-- Both local and stationary counts for a fixed junction. The lower
bound can be reached with strict positive equal-level local minima.
At zero a one-sided local minimum is allowed in the local count.
The stationary budget counts multiplicities at positive rates. -/
theorem localOrder (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    {lengths:ℝ→ℝ→Prop} (full:lengths L₁ L₂) (caps:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) :
    LocalLaw K b c L₁ L₂ (ClassAt K b c lengths LocalRates) ∧
    LocalLaw K b c L₁ L₂ (ClassAt K b c lengths CriticalRates) ∧
    LocalLaw K b c L₁ L₂ (StrictFixed b c K L₁ L₂):=by
  have loc (n:ℕ) (h:ClassAt K b c lengths LocalRates n) : (n:ℝ)≤10^21*Phi K L₁ L₂:=by
    obtain ⟨d,e,p,_,_,_,g,o⟩:=h
    exact countAt g (caps _ _ p).1 (caps _ _ p).2 (.inl o)
  refine ⟨localPeak kp bp cp unit l r (fun _ h=>(strictLists full h).1) loc,
    localPeak kp bp cp unit l r (fun _ h=>(strictLists full h).2) ?_,
    localPeak kp bp cp unit l r (fun _ h=>h) (fun _ h=>loc _ (strictLists full h).1)⟩
  rintro n ⟨d,e,p,_,_,_,g,o⟩
  exact countAt g (caps _ _ p).1 (caps _ _ p).2 (.inr o)

#print axioms localOrder

end Junction
end RealRestart

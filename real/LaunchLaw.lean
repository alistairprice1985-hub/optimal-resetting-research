import LaunchComparisons
import FineLargeOrder

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Spacing Spacing.PositionBase Spacing.PositionCap
variable {lengths:ℝ→ℝ→Prop}
variable (kp:1≤K) (l:0<L₁) (r₀:0<L₂)
  (full:lengths L₁ L₂) (caps:∀d e,lengths d e → d≤L₁ ∧ e≤L₂)
include kp l r₀ full caps

/-- Counts of optimal rates, local minima and stationary points
measured directly by expected first visits. The largest values
are taken separately over media. -/
theorem free :
    ∃m n p,Largest (Can K lengths GlobalRates) m ∧ Largest (Can K lengths LocalRates) n ∧
      Largest (Can K lengths CriticalRates) p ∧
      Phi K L₁ L₂≤10^41*(m:ℝ) ∧ m≤n ∧ (n:ℝ)≤10^21*Phi K L₁ L₂ ∧
      Phi K L₁ L₂≤10^41*(1+(p:ℝ)) ∧ (p:ℝ)≤10^21*Phi K L₁ L₂:=by
  rw [can globalRates,can localRates,can stationaryRates]
  exact allMaxima kp l r₀ full caps

theorem freeSmall (ep:0<ε) (em:ε≤1) :
    ∃ n:ℕ,Largest (Can K lengths (Achieves (1+ε))) n ∧ 1≤n ∧
      resolutionScale (Phi K L₁ L₂) ε≤10^41*(n:ℝ) ∧
      (n:ℝ)≤10^28*resolutionScale (Phi K L₁ L₂) ε:=by
  rw [can (weakRates (1+ε))]
  exact maximumAt kp l r₀ ep em full caps

omit full caps in
theorem freeLarge (qt:2≤q) :
    ∃n p:ℕ,Largest (Can K (fun x y=>x=L₁ ∧ y=L₂) (Achieves q)) n ∧
      Largest (Can K (fun x y=>x≤L₁ ∧ y≤L₂) (Achieves q)) p ∧
      1≤n ∧ n≤p ∧ largeScale K L₁ L₂ q≤56*(n:ℝ) ∧ (p:ℝ)≤25*largeScale K L₁ L₂ q:=by
  rw [can (weakRates q),can (weakRates q)]
  obtain ⟨m,n,p,_,a,b,i,j,t,u,h⟩:=largeOrder kp l r₀ qt
  exact ⟨n,p,a,b,i.trans j,t,u.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr j) (by norm_num)),h⟩

variable (bp:0<b) (cp:0<c) (unit:b+c=1)
include bp cp unit

theorem fixed :
    CountLaw b c K L₁ L₂ (At K b c lengths GlobalRates) ∧
    LocalLaw K b c L₁ L₂ (At K b c lengths LocalRates) ∧
    LocalLaw K b c L₁ L₂ (At K b c lengths CriticalRates):=by
  refine ⟨fixedOrder kp bp cp unit l r₀ (atLower full) (atUpper caps),?_⟩
  rw [atSite localRates,atSite stationaryRates]
  have p:=localOrder kp bp cp unit l r₀ full caps
  exact ⟨p.1,p.2.1⟩

omit cp in
theorem nearStart (half:1≤2*c) (sm:min L₁ L₂≤b) :
    ∃n:ℕ,Largest (At K b c lengths GlobalRates) n ∧ 1≤n ∧
      1+front K b L₁ L₂≤10^212*(n:ℝ)^4 ∧
      (n:ℝ)^4≤10^88*(1+front K b L₁ L₂):=
  (uniformNearStart kp bp half unit l r₀ sm (atLower full) (atUpper caps)).1

theorem fixedSmall (ep:0<ε) (em:ε≤1) :
    ∃n:ℕ,Largest (At K b c lengths (Achieves (1+ε))) n ∧ 1≤n ∧
      (limitingWeight b c L₁ L₂)^64*resolutionScale (fixedScale K b c L₁ L₂) ε≤10^93*n ∧
      (n:ℝ)≤10^29*resolutionScale (fixedScale K b c L₁ L₂) ε:=
  prescribedSmall kp bp cp unit l r₀ ep em (positionClasses full caps _)

theorem fixedLarge (qt:2≤q) :
    ∃n:ℕ,Largest (At K b c lengths (Achieves q)) n ∧ 1≤n ∧
      limitingWeight b c L₁ L₂*(1+Real.log (fixedScale K b c L₁ L₂)/Real.log q)≤2100*n ∧
      (n:ℝ)≤33*(1+Real.log (fixedScale K b c L₁ L₂)/Real.log q):=
  prescribedLarge kp bp cp unit l r₀ qt (positionClasses full caps _)

#print axioms free
#print axioms freeSmall
#print axioms freeLarge
#print axioms fixed
#print axioms nearStart
#print axioms fixedSmall
#print axioms fixedLarge

end RealRestart.Launch

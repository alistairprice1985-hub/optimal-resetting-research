import SerialGraphKnots
import DelayLimit

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain Mixture
namespace SerialGraph
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem delayGood (h : R) : Good (fun t => h-t) :=
  ⟨h,fun _ => -1,Bdd.const _,by intro t; grind⟩

theorem paidBridge {a : R} {ws : List R} {n : Nat} (ha : 0 < a)
    (len : ws.length=n) (pos : ∀ v ∈ ws, 0 < v) (sum : ws.sum=1)
    (h t r : R) (hr : 0 ≤ r) :
    Delay.paid (fun u => h-u) (mean (graph a n) (states n) (fixed ws)) t r =
      Delay.paidMean a h ws t r := by
  classical
  have u := Upper.uniqueMean ha hr ws ws 0 (Upper.objective a ws ws 0 r)
    (by rw [Prescription.sameWeights]; exact sum)
    (by rw [Prescription.sameWeights]; exact pos)
  rw [Prescription.sameWeights] at u
  rw [Delay.paid,fixedMean ha len pos sum t hr (u.mpr rfl)]
  by_cases e : r=0
  · subst r
    simp only [Delay.paidMean,Upper.objective,Prescription.sameWeights,if_true]
    grind
  · simp only [Delay.paidMean,Upper.objective,Prescription.sameWeights,if_neg e]
    rw [show r*(h-t) = (h-t)*r by grind]

/-- Fixed generator, fixed full-support law, affine delay. This gives
the sharp N-1 power and limiting constant with the same finite-chain
mean and delay convention as FiniteChain.delay. -/
theorem delay (hc : CompleteUnit R) (m : Nat) :
    let N := m+2
    ∃ (a h : R) (ws : List R), 0 < a ∧ 0 < h ∧ 2*h < 1 ∧ ws.length=N ∧
      Ready (graph a N) (states N) (fixed ws) N ∧ Good (fun t => h-t) ∧
      let f := Delay.paid (fun t => h-t) (mean (graph a N) (states N) (fixed ws))
      (∀ t, f t 0 = 1-h) ∧
      ∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t : R, 0<t → t<δ →
      t < h ∧ (∃ x, Sharp.Minimizes (f t) x) ∧
      ∀ x, Sharp.Minimizes (f t) x →
         0 < x ∧ x < u ∧
         -(u*t) ≤ ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ∧
         ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ≤ u*t := by
  classical
  obtain ⟨a,h,ws,ha,hp,hu,len,pos,norm,dur,lim⟩ := Delay.exactDelay hc m
  have e := paidBridge ha len pos norm h
  refine ⟨a,h,ws,ha,hp,hu,len,ready ha len pos norm,delayGood h,?_,?_⟩
  · intro t
    rw [e t 0 (by grind)]
    simp only [Delay.paidMean,if_true,dur]
  · intro u up
    obtain ⟨δ,hδ,b⟩ := lim u up
    refine ⟨δ,hδ,?_⟩
    intro t ht hs
    obtain ⟨small,⟨x,hx⟩,bound⟩ := b t ht hs
    exact ⟨small,⟨x,(minimizesEq (e t) x).mpr hx⟩,
      fun r hr => bound r ((minimizesEq (e t) r).mp hr)⟩

#print axioms paidBridge
#print axioms delay
end SerialGraph

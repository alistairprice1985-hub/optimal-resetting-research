import Onset
import SerialGraphSharp
import SerialGraphDelay
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain EventPaid
namespace Restart
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r h m : R}

open SerialGraph

/-- One fixed serial generator and an affine, positive initial law.
The exhibited objective is the unique elapsed mean. The last inequality
is uniform over all global minimizers. -/
theorem sharpInstant (hc : CompleteUnit R) (m : Nat) :
    let N := m+3
    ∃ (a : R) (xs ys : List R) (M : Fn R), 0 < a ∧ xs.length=N ∧ ys.length=N ∧
      Ready (graph a N) (states N) (varying xs ys) N ∧
      (∀ t, -1 ≤ t → t ≤ 1 → ∀ r, 0 ≤ r → ∀ v,
        Elapsed (graph a N) (states N) (varying xs ys) t 0 r v ↔ v = M t r) ∧
      (∀ t : R, -1 ≤ t → t ≤ 1 → M t 0=1) ∧
      (∀ t : R, -1 ≤ t → t ≤ 0 → ∀ r : R, 0 < r → M t 0 < M t r) ∧
      (∀ t : R, 0 < t → 2*t < 1 → ∃ r, Sharp.Minimizes (M t) r) ∧
      (∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t r : R,
        0 < t → t < δ → Sharp.Minimizes (M t) r →
        0 < r ∧ r < u ∧ -(u*t) ≤ ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ∧
        ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ≤ u*t) := by
  obtain ⟨a,x,y,ha,lx,ly,ok,z,neg,pos,lim⟩ := SerialGraph.instantaneous hc m
  refine ⟨a,x,y,mean (graph a (m+3)) (states (m+3)) (varying x y),ha,lx,ly,ok,?_,
    z,neg,pos,lim⟩
  intro t l u r hr v
  exact active_iff hc ok.distinct ok.norm (fromPhysical (ok.valid t l u)) hr

/-- A fixed generator with a fixed law. Only the mean delay varies. -/
theorem sharpPaid (hc : CompleteUnit R) (m : Nat) :
    let N := m+2
    ∃ (a h : R) (ws : List R) (M : Fn R), 0 < a ∧ 0 < h ∧ 2*h < 1 ∧ ws.length=N ∧
      Ready (graph a N) (states N) (fixed ws) N ∧ Good (fun t => h-t) ∧
      (∀ t, -1 ≤ t → t ≤ h → ∀ r, 0 ≤ r → ∀ v,
        Elapsed (graph a N) (states N) (fixed ws) t (h-t) r v ↔ v = M t r) ∧
      (∀ t, M t 0 = 1-h) ∧
      ∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t : R, 0 < t → t < δ →
      t < h ∧ (∃ x, Sharp.Minimizes (M t) x) ∧
      ∀ x, Sharp.Minimizes (M t) x →
         0 < x ∧ x < u ∧
         -(u*t) ≤ ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ∧
         ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ≤ u*t := by
  obtain ⟨a,h,ws,ha,hp,hu,len,ok,g,z,lim⟩ := SerialGraph.delay hc m
  refine ⟨a,h,ws,Delay.paid (fun t => h-t)
    (mean (graph a (m+2)) (states (m+2)) (fixed ws)),ha,hp,hu,len,ok,g,?_,z,lim⟩
  intro t l u r hr v
  exact elapsed_iff hc ok.distinct ok.norm
    (fromPhysical (ok.valid t l (by grind))) hr (by grind)

#print axioms sharpInstant
#print axioms sharpPaid
end Restart

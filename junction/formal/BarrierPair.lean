import Ripple
import BarrierLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI Arbor Prism.JunctionLink
namespace BarrierLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {b c d e r L B K M q ε : R} {n k j : Nat}
variable {f w₀ w₁ w₂ : R → R} {s : Nat → R} {hc : CompleteUnit R}

theorem fineLower (hc : CompleteUnit R) (lo : 0≤L) (hi : L≤1)
    (left : L≤d) (right : L≤e) (kp : 1≤K) (p : 0<ε) (u : ε≤1)
    (band : 1≤K*L^2*ε^10) (h : (2:R)^j≤K*L^2) (v : ε*(2:R)^n≤1) :
    ∃ k:Nat,1≤k ∧ (j+1)*(n+1)≤8388608*k ∧ Realizes hc d e K (1+ε) k := by
  obtain ⟨b,c,k,w,f,_,_,kl,o,⟨m,a⟩,t⟩:=Ripple.small hc lo hi left right kp p u band h v
  obtain ⟨Q,i⟩:=Stopped.family hc m
  refine ⟨k,kl,o,b,c,w,m,f,a,t,accepts t kl,Q,?_⟩
  intro r l
  exact ⟨(i _ l).1,(a.occupation _ l _ (i _ l).1.toLaw _).mpr rfl⟩
#print axioms fineLower
end BarrierLink


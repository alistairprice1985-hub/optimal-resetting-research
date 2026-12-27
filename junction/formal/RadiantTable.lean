import RadiantPath
import RadiantFlux
import RadiantSine

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments Clear ArmAbs
namespace Radiant
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w K L X Y p q : R} {i j n : Nat}
variable {E f g A B : R → R} {α β : Nat → R}

open YLow
variable {T U V W P Q : R → Jet R} {m : R → R}
variable {h k : R}

theorem table (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (hp : 0<h) (kp : 0<k) (x₀ : 0≤x) (y₀ : 0≤y) (pos : 0<x+y)
    (i : ∀ z, 0<z → (U (z^2)).v*C E z x = h*(S E z x*z⁻¹))
    (j : ∀ z, 0<z → (Q (z^2)).v*C E z y = k*(S E z y*z⁻¹))
    (paths : ∃ α β γ δ : Nat → R, (∀ i, 0<α i) ∧
      Expansion α (fun z => (P (z^2)).v) ∧ Expansion β (fun z => (T (z^2)).v) ∧
      Expansion γ (fun z => (V (z^2)).v) ∧ Expansion δ (fun z => (W (z^2)).v))
    (eq : ∀ r, 0<r → m r=(P r).v+(T r).v*(U r).v+
      ((V r).v+(W r).v*(r*(U r).v))*(Q r).v) :
    ∃ d : ArmAbs.Data m, d.p=x-y ∧ d.q=x+y := by
  obtain ⟨α,β,γ,δ,l,p₁,p₂,p₃,p₄⟩ := paths
  have a : -(x+y)≤x-y := by grind
  have b : x-y≤x+y := by grind
  have exp₀ : Expansion (ArmAbs.den (x+y) (x-y)) (fun z => C E z (x+y)+C E z (x-y)) :=
    (expansion hc e _).add hc (expansion hc e _)
  obtain ⟨exp₁,exp₂⟩ := oddPair hc e a b
  have exp₃ := evenGap hc e a b
  have m₂ := scaled p₂ hp
  have m₃ := scaled p₃ kp
  have m₄ := scaled p₄ (mul_pos hp kp)
  have A₀ := Radiant.product hc p₁ exp₀
  have A₁ := Radiant.product hc m₂ exp₁
  have A₂ := Radiant.product hc m₃ exp₂
  have A₃ := Radiant.product hc m₄ exp₃
  have a₀ := ((A₀.add hc A₁).add hc A₂).add hc A₃
  obtain ⟨A,rA⟩ := a₀.entire.represent hc
  obtain ⟨B,rB⟩ := exp₀.entire.represent hc
  refine ⟨⟨x+y,x-y,_,α,(fun n => h*β n),(fun n => k*γ n),(fun n => h*k*δ n),
    A,B,pos,a,b,a₀.entire,exp₀.entire,rA,rB,?_,
    fun n => ⟨l n,m₂.entire.nn n,m₃.entire.nn n,m₄.entire.nn n⟩,fun n => rfl⟩,rfl,rfl⟩
  intro r hr
  obtain ⟨z,hz,u⟩ := DiskProof.positiveRoot hc hr
  rw [←u,a₀.eq rA hz,exp₀.eq rB hz,eq _ (power_pos hz 2)]
  exact combine e hz (i z hz) (j z hz) _ _ _ _

end Radiant


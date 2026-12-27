import SemigroupDerivative

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem regMix (a:R) (p : RegTree c b d e U) (q : RegTree c b d e V) :
    RegTree c b d e (mix a U V) :=
  ⟨p.trunk.add (q.trunk.scale a),p.bridge.add (q.bridge.scale a),
   p.back.add (q.back.scale a),p.side.add (q.side.scale a)⟩

theorem diffActs (p : Equation c b d e (1+r) W (mix a U (unit R)) V H)
    (u : a=r*V.back 0) :
    Acts c b d e r W V (mix (-1) V U) := by
  intro s
  have h := raiseEq p s
  have eq : mix (s-(1+r)) (mix a U (unit R)) V =
      mix (-1) (feed s r V) (mix (-1) V U) := by
    rw [u]
    unfold mix feed unit
    congr 1 <;>funext x <;>unfold pair refuel <;>grind
  rw [eq] at h
  exact ⟨_,h⟩

theorem Frame.resolvent (D₀ : Frame c b d e r W) (p : RegTree c b d e U) :
    ∃ V, Acts c b d e r W V (mix (-1) V U) := by
  have i := D₀.charge
  have l := D₀.net.lengths.2.2.1
  have y : 0<1+r := by grind
  obtain ⟨B,m,k⟩ := splitTol (zero_lt_one (R:=R)) y
  obtain ⟨X,_,f⟩ := D₀.net.solve D₀.comp (le_of_lt y) p
  obtain ⟨Y,_,g⟩ := D₀.net.solve D₀.comp (le_of_lt y) (unitReg c b d e)
  have q := (sizeMajor g D₀.comp y (le_of_lt m)
    (by rw [k];exact sizeUnit _ _ _ _)).k 0 ⟨le_refl _,l⟩
  have j := mul_le_mul_of_nonneg_left q.2 i
  have z : 0<1-r*Y.back 0 := by grind
  let a := (1-r*Y.back 0)⁻¹*(r*X.back 0)
  have h : (1-r*Y.back 0)*a=r*X.back 0 := by
    unfold a
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  refine ⟨mix a X Y,diffActs (combine f g D₀.comp a) ?_⟩
  dsimp only [mix,pair];grind

end Stopped

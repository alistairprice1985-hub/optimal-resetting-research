import PrismDirect
import PrismLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

open Witness
variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.problem (hc : CompleteUnit R) (hk : 1≤K) (l : 32000*K*s=1) :
    Problem (oriented b c w₀ w₁ w₂) c b d e s K m := by
  have h := p₀.solution.1
  obtain ⟨v,u,w⟩ := h.floor
  obtain ⟨i,j,r,o,f⟩ := h.lengths
  exact problemOfSpeed hc v i j r u w o f l h.expected (p₀.low hc hk l)

theorem Physical.main (hc : CompleteUnit R) (hk : 1≤K)
    (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r) (hz : 1≤Z)
    (ha : 12800≤A) (hd : 1≤D) (l : Allowed d K k) (h : ((k+13:Nat):R)≤A*D)
    (v : 0<a) (cut : 32000*a^2=1) (mode : Mode d (K⁻¹*a^2) w₁) (n : Nat) :
    Bridge.Long m n K Z A D := by
  have y := DiskProof.square v
  have t := mul_pos (inverseScale hk).1 y
  have ct := scaleCut hk cut
  have p := p₀.problem hc hk ct
  obtain ⟨X,i,g⟩ := mode.peak hc t p.graph.back.floor
  obtain ⟨T⟩ := p.graph.family hc
  obtain ⟨Y,low⟩ := p.low hc hk T n (Or.inl mode)
  have b₁ := capX hk y (Or.inl cut) l i.inside.2 g
  obtain ⟨f,e₀,r₀⟩ := primal p₀ hc hk hr w j eq hz v cut ha n (order (k+13) 4480)
  have direct : Direct m T.moment f K Z a A n (k+13) :=
    ⟨1,(2^80)^28,1+X,28,4480,e₀,cut,r₀,p₀.solution.2 _,T.ladder hc _,
      p₀.upperAt hc (by grind) y (by grind),by
        have := mul_le_mul_of_nonneg_left (show a^2≤1 by grind) (le_of_lt y)
        grind,T.directProbe hc y hk p.length i _,b₁⟩
  have slow : Witness.Slow m n K Z A D := ⟨a,_,c,Y,T.moment,f,k+13,h,low,Or.inl direct⟩
  exact slow.long hc hk ha hd

#print axioms Physical.main

end Prism

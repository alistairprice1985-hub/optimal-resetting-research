import PrismHear
import PrismCases
import BackdropDivide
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
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

open Witness
variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.pocket (hc : CompleteUnit R) (hk : 1≤K)
    (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r)
    (hz : 1≤Z) (ha : 16004≤A) (hd : 1≤D) (l : Allowed e K k)
    (h : ((k+13:Nat):R)≤A*D) (v : 0<a) (cut : 1024000*a^2=1)
    (mode : Mode e (K⁻¹*a^2) w₂)
    (l₀ : 2^tinyOrder (order (k+13) 16004)*c≤1) (n : Nat) : Bridge.Long m n K Z A D := by
  have y := DiskProof.square v
  have t := mul_pos (inverseScale hk).1 y
  have ct := scaleCut hk (show (32000:R)*(32*a^2)=1 by grind)
  have p := p₀.problem hc hk ct
  obtain ⟨X,i,g⟩ := mode.peak hc t p.graph.side.floor
  obtain ⟨F⟩ := p.graph.family hc
  have t₁ := mode.up (mul_le_mul_of_nonneg_left (show a^2≤32*a^2 by grind)
      (le_of_lt (inverseScale hk).1))
  obtain ⟨Y,low⟩ := p.low hc hk F n (Or.inr t₁)
  have b₁ := capX hk y (Or.inr cut) l i.inside.2 g
  have e₀ := lt_of_lt_of_le i.inside.1 i.inside.2
  obtain ⟨S₀,M₀,U₀,Y₀,table,val,arm⟩ := p₀.tables hc hk e₀ y
  obtain ⟨_,_,_,_,_,_,panel⟩ := p₀.panel hc (by grind)
  obtain ⟨D₀,quiet⟩ := divide hc hk p₀ hr w j eq hz v cut (Witness.segment K S₀) M₀
    (fun _ h => table.axis hk h) table.center0
    (fun _ => segmentLadder hk (table.path _)) table.center
  have probe := fun i' => sideProbe hc y hk p₀.solution.1.floor.2.2 i val (table.arm i')
  obtain ⟨f,d,det,z,o⟩ := panel.hear (A:=A) table p₀ hc hk hr w j eq hz v cut (largeCash cut)
    rfl (by grind) (by grind) hd h arm (show X≤2^(k+13) by grind) probe l₀ quiet n
  obtain ⟨u,q⟩ := Witness.cutoff (by grind : 12800≤A) v low.cutoff (Or.inr cut)
  refine ⟨a,_,c,Y,F.moment,f,d,u,q,low,det,z,Or.inr ⟨S₀,table.path n,?_,o⟩⟩
  intro x hx
  rw [table.path0 x hx]
  have r := ((p₀.path.sin hc p₀.path.density).signs _ (le_of_lt hx)).1
  change (1:R)^1≤(T x).S.v at r
  grind

#print axioms Physical.pocket

end Prism

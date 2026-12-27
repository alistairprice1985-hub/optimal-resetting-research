import ArmAbsGround
import ArmAbsSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open Variation

theorem Data.force (hc:CompleteUnit R) (d:ArmAbs.Data (m 0)) (lad:∀ n,Ladder m n)
    (r:Roots (Stationary m) n t F)
    (flat:∀ i,i<k → d.v i=d.v (i+1)) : ∃ ℓ,Pattern d.inc 0 (k+n) 1 ℓ := by
  obtain ⟨X,x⟩ := table hc d.ea
  obtain ⟨Y,y⟩ := table hc d.eb
  have c : Chart d X Y := ⟨x,y⟩
  have o := c.model hc lad (fun _ _=>rfl)
  have v (j:Nat) (l:j<k) : osc X Y j 0=0 := by
    rw [c.origin,flat j l];grind
  obtain ⟨u,G,h⟩ := appendZeros (converted o r) v
  obtain ⟨j,stop⟩ := c.stop hc
  generalize e:k+n=a at *
  cases a with
  | zero => exact ⟨fun _=>0,by intros;omega,by intros;omega,by intros;omega⟩
  | succ a =>
    obtain ⟨L,w⟩ := h.samples hc o.smooth
    obtain ⟨ℓ,l,b,f⟩ := extract hc o.smooth stop (j:=j) (by omega) w
    exact ⟨ℓ,l,b,fun i a=>(c.sign _ _).mp (f i a)⟩

theorem Data.count (hc:CompleteUnit R) (d:ArmAbs.Data (m 0)) (lad:∀ n,Ladder m n)
    (r:Roots (Stationary m) n t F)
    (flat:∀ i,i<k → d.v i=d.v (i+1)) : n+k≤3 := by
  obtain ⟨ℓ,_,l,u⟩ := d.force hc lad r flat
  by_cases a:n+k≤3
  · exact a
  have := u 0 (by omega)
  have := u 1 (by omega)
  have := u 2 (by omega)
  have := u 3 (by omega)
  exact False.elim (d.noFour hc _ _ _ _ (l 0 (by omega)) (l 1 (by omega)) (l 2 (by omega))
    (by grind) (by grind) (by grind) (by grind))
#print axioms Data.count
end ArmAbs

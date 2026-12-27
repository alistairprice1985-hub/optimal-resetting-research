import SwitchInverse
import SwitchEvents
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

open EventPaid FiniteChain

theorem designedEvents (hc : CompleteUnit R) (z : Bool) (cs : List R)
    (pos : ∀ c∈cs, 0<c) :
    ∃ (F : Matrix R) (ks : List Nat) (M : R → R → R),
      ks.length=2*cs.length+1+z.toNat ∧ ks.Nodup ∧ 0∈ks ∧
      normalized (point R) ks ∧
      Physical (Transient.fixed F) ks (point R) 0 ∧
      (∀ i∈ks, 0 < act ks F (fun _ => 1) i) ∧ Wins M z cs ∧
      ∀ r, 0≤r →
        (∃ S : R → R, Survival S ∧ ∃ w j b, Clocks S ks F r w j b) ∧
        (∀ c : R, 0≤c → ∃ D : EventPaid.Charge R, D.cost=c) ∧
        ∀ (S : R → R) (w j b : Nat → R), Survival S → Clocks S ks F r w j b →
          ∀ D : EventPaid.Charge R,
            Converges (fun n => avg ks (point R · 0)
              (elapsed ks w j b (kernel F (point R · 0) 0) (point R · 0) D n))
              (M D.cost r) := by
  obtain ⟨F,ks,l,d,m,n,ok,k,w⟩ := inverseFinite hc z cs pos
  refine ⟨F,ks,withDelay (Transient.fixed F) ks (point R) 0,l,d,m,n,ok,k,w,?_⟩
  intro r rp
  refine ⟨clocksExist hc ok.escape rp,fun c cp => ⟨constant c cp,constantCost c cp⟩,?_⟩
  intro S w j b s cl D
  exact (fromClocks hc s d n ok rp cl D).2

#print axioms designedEvents
end Switch.Design

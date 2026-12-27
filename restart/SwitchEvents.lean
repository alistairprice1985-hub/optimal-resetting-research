import SwitchList
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open EventPaid FiniteChain

/-- Event-budget version with just a matrix and a probability vector.
The rate and cost vary. All other physical inputs stay fixed. -/
theorem eventSwitches (hc : CompleteUnit R)
    (A : Matrix R) (u : Nat → R) (nd : xs.Nodup)
    (off : Off xs A) (row : Row xs A) (esc : Escapes xs A)
    (pn : ∀ i∈xs, 0≤u i) (mass : total xs u=1) :
    ∃ (M : R → R → R) (cs : List R),
      cs.length≤(xs.length-1)/2 ∧ (∀ c∈cs, 0<c) ∧ Realizes M cs ∧
      ∀ r, 0≤r →
        (∃ S : R → R, Survival S ∧ ∃ w j b, Clocks S xs A r w j b) ∧
        (∀ c : R, 0≤c → ∃ D : EventPaid.Charge R, D.cost=c) ∧
        ∀ (S : R → R) (w j b : Nat → R), Survival S → Clocks S xs A r w j b →
          ∀ D : EventPaid.Charge R,
            Converges (fun n => avg xs u (elapsed xs w j b (kernel A u 0) u D n))
              (M D.cost r) := by
  let H := Transient.fixed A
  let p := fun i (_ : R) => u i
  have ok : Physical H xs p 0 := fromGraph nd off row esc pn
  have norm : normalized p xs := by
    intro t
    rw [blendTotal,←mass]
    apply congrTotal
    intro i _
    unfold p; grind
  have a : ∀ i j, Good (H i j) := fun i j => Good.const _
  have d : ∀ i, Good (p i) := fun i => Good.const _
  obtain ⟨cs,l,k,z⟩ := finiteSwitches hc a nd d norm ok
  refine ⟨withDelay H xs p 0,cs,l,k,z,?_⟩
  intro r rp
  refine ⟨clocksExist hc ok.escape rp,fun c cp => ⟨constant c cp,constantCost c cp⟩,?_⟩
  intro S w j b s cl D
  exact (fromClocks hc s nd norm ok rp cl D).2

#print axioms eventSwitches
#print axioms Switch.holtz
#print axioms Switch.finiteSwitches
#print axioms Switch.positiveUpper
#print axioms Switch.lower
#print axioms Switch.positiveLower
#print axioms Switch.physicalRealizes
end Switch

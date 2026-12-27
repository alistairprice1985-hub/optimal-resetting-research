import TwinExp
import TwinSwitch
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}

open Moments

def speed (v:R) := v/50000000
def rate (v:R) := (speed v)^2

theorem speedId (v:R) : 50000000*speed v=v := divSolve (by grind) _
theorem speedPos (l : 0<v) : 0<speed v := by have := speedId v;grind
theorem rateId (v:R) : 2500000000000000*rate v=v^2 := by
  have := congrArg (fun t:R => t^2) (speedId v)
  unfold rate;grind
theorem rateNonneg (v:R) : 0≤rate v := sq_nonneg
theorem ratePos (l : 0<v) : 0<rate v := power_pos (speedPos l) _
theorem rateStrict (i : 0≤x) (j : x<y) : rate x<rate y := by
  have := rateId x;have := rateId y
  have := mul_pos (show 0<y-x by grind) (show 0<x+y by grind)
  grind
theorem rateOrder (i : 0≤x) (j : 0≤y) : rate x≤rate y ↔ x≤y := by
  constructor
  · intro p
    by_cases m : y<x
    · have := rateStrict j m;grind
    grind
  intro p
  by_cases m : x<y
  · exact le_of_lt (rateStrict i m)
  rw [show x=y by grind];exact le_refl _

theorem rateExists (hc : CompleteUnit R) (j : 0<r) : ∃ v, 0<v ∧ rate v=r := by
  obtain ⟨z,h,y⟩ := DiskProof.positiveRoot hc j
  refine ⟨50000000*z,by grind,?_⟩
  have := rateId (50000000*z);grind

theorem under (i : 0≤v) (l : v≤10000) : 10000000*rate v≤1 := by
  have := mul i i l l; have := rateId v;grind

def combo (v P S U W x y:R) := v*P+5000000000000000*(S*x+U*y+W*v*x*y)

structure Panel (P S V W:R → R) : Prop where
  base : ∀ v, 0≤v → 0≤P v
  side : ∀ v, 0<v → 1≤S v ∧ 1≤V v ∧ 1≤W v
  localize : ∀ v, 0<v → v≤10000 → P v≤2 ∧
    10000*S v≤10001 ∧ 10000*V v≤10001 ∧ 10000*W v≤10001

structure Data (E P S V W:R → R) (p:R) (f:R → R) : Prop where
  smooth : ∃ g, Short.D f g
  growth : ∀ r,0≤r → r≤24*f r
  initial : f 0=P 0+30000000000000000*p
  formula : ∀ v, 0<v → v*f (rate v)=
    combo v (P v) (S v) (V v) (W v) (tan E (5*(p*v))) (tan E (p*v))
end Twin

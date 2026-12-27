import DepthValue
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}
namespace Depth
variable {qs : List R}

def pick (x d : R) (i : Nat) := x+((2*i+1:Nat):R)*d
def crest (x d : R) (i : Nat) := x+((2*i+2:Nat):R)*d
def mesh (x d : R) (m : Nat) := (List.range m).map (pick x d)

theorem meshLen (x d : R) (m : Nat) : (mesh x d m).length=m:=by simp [mesh]
theorem meshIff : a∈mesh x d m ↔ ∃i,i<m ∧ pick x d i=a := by simp [mesh]
theorem separate (pd : 0<d) (x : R) (h : i<j) :
    pick x d i<crest x d i ∧ crest x d i<pick x d j := by
  unfold pick crest
  have a:=mul_lt_mul_of_pos_right
    (natCast_lt_natCast_of_lt (R:=R) (2*i+1) (2*i+2) (by omega)) pd
  have b:=mul_lt_mul_of_pos_right
    (natCast_lt_natCast_of_lt (R:=R) (2*i+2) (2*j+1) (by omega)) pd
  grind (ematch := 0)

theorem distinct (x : R) (pd : 0<d) (m : Nat) : (mesh x d m).Nodup:=by
  unfold mesh List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j u
  rcases (show i<j ∨ j<i by omega) with h|h
  · have :=separate pd x h;grind
  have :=separate pd x h;grind

theorem inside (pd : 0<d) (w : (n:R)*d≤y-x) (m : 2*i+1<n) :
    x<pick x d i ∧ pick x d i<y:=by
  have l:=natCast_lt_natCast_of_lt (R:=R) 0 (2*i+1) (by omega)
  rw [Semiring.natCast_zero] at l
  have :=mul_pos l pd
  have :=mul_lt_mul_of_pos_right (natCast_lt_natCast_of_lt _ _ m) pd
  unfold pick;grind (ematch := 0)

theorem apart (pd : 0<d) (x : R) (i j : Nat) :
    d≤crest x d i-pick x d j ∨ d≤pick x d j-crest x d i := by
  unfold crest pick
  by_cases v : j≤i
  · have l:=natCast_le_natCast_of_le (R:=R) (2*j+1+1) (2*i+2) (by omega)
    rw [Semiring.natCast_succ] at l
    have :=mul_le_mul_of_nonneg_right l (le_of_lt pd);grind (ematch := 0)
  have l:=natCast_le_natCast_of_le (R:=R) (2*i+2+1) (2*j+1) (by omega)
  rw [Semiring.natCast_succ] at l
  have :=mul_le_mul_of_nonneg_right l (le_of_lt pd);grind (ematch := 0)
#print axioms distinct
#print axioms apart
end Depth

end Optical.Taper

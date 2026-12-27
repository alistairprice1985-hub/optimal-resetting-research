import BridgeDerivative
import BridgeExtension
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u v' d' : C R} {f g : Map R}

theorem Germ.sub (a : Germ n f u) (b : Germ n g u) :
    Germ n (fun z => f z-g z) u := by
  have e : (fun z => f z-g z) = (fun z => f z+real (-1)*g z) := by
    funext z
    apply ext <;> simp <;> grind
  rw [e]
  exact a.add ((Germ.const _).mul b)

structure Analytic (n : Nat) (f df : Map R) (u : C R) : Prop where
  diff : Deriv f u (df u)
  regular : Germ n df u
  primal : Germ n f u
end Bridge

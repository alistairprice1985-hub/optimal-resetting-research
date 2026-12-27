import CorrectCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Cell
variable {e x h q : Nat → R} {α X H Q : R}
theorem slopeDiff {a b c t : R} (p : 0<a) (r : 6*b^2=α+H*a)
    (j : 3*(a^8+3)*c=b^2*((a^8)^2+9*a^8+54)) (y : a*t=c-α) :
    3*(a^8+3)*(t-H)=b^2*a^7*(a^8-9) := by
  have k := congrArg (fun v => 3*(a^8+3)*v) r
  have m := congrArg (fun v => 3*(a^8+3)*v) y
  dsimp only at k m
  exact le_antisymm (YLow.cancel p (by grind)) (YLow.cancel p (by grind))
theorem asymptotics (el : Lim e 0)
    (xp : ∀ i, 0<x i) (xp0 : 0<X) (a0 : 6*X^2=α)
    (size : ∀ i, 6*(x i)^2=α+H*e i)
    (terms : ∀ i, 3*((e i)^8+3)*(h i-H)=(x i)^2*(e i)^7*((e i)^8-9) ∧
      15*((e i)^8+3)*q i=(x i)^4*(2*((e i)^8)^3+30*((e i)^8)^2+315*(e i)^8+1701))
    (eq : 45*(Q-α^2)=(3*X)^4) :
    Lim x X ∧ Lim (fun i => ((e i)^8+3)*x i) (3*X) ∧ Lim h H ∧ Lim q Q := by
  have l : Lim x X := by
    apply Lim.root _ xp0 (fun i => le_of_lt (xp i))
    exact (Lim.const 6).ratio ((Lim.const α).add ((Lim.const H).mul el)) (by grind)
      (Late.all size) (by grind)
  have z := el.pow 8
  have b := z.add (Lim.const 3)
  have j : Lim (fun i => h i-H) 0 := by
    exact ((Lim.const 3).mul b).ratio ((l.sq.mul (el.pow 7)).mul (z.sub (Lim.const 9)))
      (by grind) (Late.all fun i => (terms i).1) (by grind)
  refine ⟨l,(b.mul l).congr (fun _ => rfl) (by grind),
    (j.add (Lim.const H)).congr (fun i => by grind) (by grind),?_⟩
  have k := ((((Lim.const 2).mul z.cube).add ((Lim.const 30).mul z.sq)).add
    ((Lim.const 315).mul z)).add (Lim.const 1701)
  apply ((Lim.const 15).mul b).ratio ((l.pow 4).mul k) (by grind)
    (Late.all fun i => (terms i).2)
  rw [←a0] at eq
  grind
#print axioms asymptotics
end Cell
end Correct

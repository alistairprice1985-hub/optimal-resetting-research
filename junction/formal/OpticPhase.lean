import OpticTile
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
variable {J : Tile R} {E : R → R}
def Phase (J : Tile R) (z W : C R) :=
  ∃ T : R → C R, CP J.len T (fun t => real (2*J.σ t)*z*T t) ∧ T 0=W ∧ T J.len=real 1
theorem Calibrated.clock (p : Calibrated J y) (e : Switch.BM.Exponential E)
    (u : y=E (-2*s)) : I J.σ J.len=s := by
  have h := Eq.trans (p.2.2 E e) u
  by_cases l : I J.σ J.len<s
  · have := e.strict (show -2*s< -2*I J.σ J.len by grind);grind
  by_cases r : s<I J.σ J.len
  · have := e.strict (show -2*I J.σ J.len< -2*s by grind);grind
  grind
theorem Calibrated.phase (p : Calibrated J y) (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (l : 0≤J.len) (u : y=E (-2*s)) (i : 0≤L) :
    Phase J (real L) (real (E (-2*s*L))) := by
  have q := p.clock e u
  have g := ((Pr.primitive p.1 hc).scale hc (2*L)).minus (Pr.const hc (2*L*s)) hc
  have t := expInt hc e g (by
    intro x r
    have := mul_nonneg i (le_of_lt (p.2.1 _ r));grind)
  refine ⟨fun x => real (E (2*L*I J.σ x-2*L*s)),?_,?_,?_⟩
  · apply (CP.scalar hc t).change
    intro x _ _
    apply Bridge.ext <;> simp <;> grind
  · dsimp only;rw [p.1.zero hc l,show 2*L*0-2*L*s= -2*s*L by grind]
  dsimp only;rw [q,show 2*L*s-2*L*s=0 by grind,e.zero]
#print axioms Calibrated.phase
end Optical

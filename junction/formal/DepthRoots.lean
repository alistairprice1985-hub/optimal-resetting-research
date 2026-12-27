import DepthValue
import FarArmCubic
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

open Short FarArm
theorem isolate (s : qs.Nodup) (l : x∈qs) :
    ∃ ps:List R,x∉ps ∧ ∀ r,prod qs r=(r-x)^2*prod ps r := by
  induction qs with
  | nil => simp at l
  | cons y ys ih =>
    obtain ⟨u,v⟩:=List.nodup_cons.mp s
    rcases List.mem_cons.mp l with h|h
    · subst y;exact ⟨ys,u,fun _=>rfl⟩
    obtain ⟨ps,a,b⟩:=ih v h
    refine ⟨y::ps,?_,?_⟩
    · simp only [List.mem_cons];grind
    intro r
    rw [prod,b,prod]
    grind

theorem doubly (qs : List R) :
    ∃ g h,Short.D (prod qs) g ∧ Short.D g h := by
  induction qs with
  | nil => exact ⟨_,_,Short.D.const 1,Short.D.const 0⟩
  | cons x xs ih =>
    obtain ⟨g,h,a,b⟩:=ih
    have l:=square (shiftBy x)
    have m:=scale (shiftBy x) ((2:R)*1)
    exact ⟨_,_,l.mul a,((m.mul a).add (l.mul b))⟩

theorem curvy (s : qs.Nodup) (l : x∈qs) :
    ∃ g h,Short.D (prod qs) g ∧ Short.D g h ∧ prod qs x=0 ∧ g x=0 ∧ 0<h x := by
  obtain ⟨ps,a,b⟩:=isolate s l
  obtain ⟨g,h,p,w⟩:=doubly ps
  have t:=prodPos a
  have m:=square (shiftBy x)
  have z:=scale (shiftBy x) ((2:R)*1)
  rw [show prod qs=(fun r=>(r-x)^2*prod ps r) from funext b]
  refine ⟨_,_,m.mul p,(z.mul p).add (m.mul w),?_,?_,?_⟩ <;>dsimp only <;>grind
#print axioms curvy
end Depth

end Optical.Taper

import StoppedBlocks
import StoppedIntegral
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol
variable {U : Ultra R} {W N H : R → Nat → R} {A : R}

def Trace (U : Ultra R) (W : R → Nat → R) (F : R → R) :=
  ∀ t,0≤t → Lim U (fun h => W h (tick h t)) (F t)

structure Decay (S : R → R) : Prop where
  dec : ∀ x y,0≤x → x≤y → S y≤S x
  range : ∀ x,0≤x → 0≤S x ∧ S x≤1

theorem extract (hc : CompleteUnit R) (p : U.ev (fun h => Control (W h) (N h) (H h) h e C B A))
    (d : Decay S) (w : Trace U W F) (g : Trace U N G) (s : Trace U H S) :
    Envelope F G S e C B := by
  obtain ⟨_,j⟩:=often p
  refine ⟨d.dec,d.range,j.coeff,j.tail,?_⟩
  intro x y i l
  have r:=le_trans i l
  have n (h) (a : Control (W h) (N h) (H h) h e C B A) : tick h x≤tick h y :=
    (tickAt hc a.step i).mono (tickAt hc a.step r) a.step l
  have v : Lim U (fun h => duration h (tick h x) (tick h y)) (y-x) :=
    (tickLim hc U r).sub (tickLim hc U i)
  have m := ((Lim.const U e).add ((Lim.const U C).mul v)).add
    ((Lim.const U B).mul ((s x i).sub (s y r)))
  have t:=m.add ((Lim.const U A).mul (Lim.tiny U))
  rw [Semiring.mul_zero,Semiring.add_zero] at t
  have a:=(w y r).sub (w x i)
  exact ⟨(v.mul ((g x i).sub t)).le a (expand p (fun h u => (u.block (n h u)).1)),
    a.le (v.mul ((g x i).add t)) (expand p (fun h u => (u.block (n h u)).2)),
    ((g x i).sub m).le (g y r) (expand p (fun h u => (u.osc _ _ (n h u)).1))⟩

theorem propagate (hc : CompleteUnit R)
    (p : ∀ e,0<e → ∃ C B A, U.ev (fun h => Control (W h) (N h) (H h) h e C B A))
    (d : Decay S) (w : Trace U W F) (g : Trace U N G) (s : Trace U H S)
    (l : 0≤t) : Integral G t (F t-F 0) := by
  have z : EnvelopeAll F G S := by
    intro e i
    obtain ⟨_,_,_,v⟩:=p e i
    exact ⟨_,_,extract hc v d w g s⟩
  exact z.integral hc l
#print axioms propagate

end Stopped

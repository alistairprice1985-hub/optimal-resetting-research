import SwitchBMSweep
import SwitchBMFade
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}


theorem mixFade (m : Valid μ) (e : ∀ a, 0<a → Fades (F a)) :
    Fades (fun x => mix μ (fun a => F a x)) := by
  induction μ with
  | nil => exact Fades.zero
  | cons i μ ih =>
    exact ((e _ m.head.1).scale i.2).add (ih m.tail)

theorem layerFade (e : Exponential E) (h : Good ws) (l : 0<s) (u : 0<a) (v : 0<b) :
    Fades (fun x => run ws (layer E a b x) s) := by
  have d : Nice (fun x : R => x*x) := Nice.id.mul Nice.id
  have p (x : R) (l : 0<x) : x*x≠0 := by have := mul_pos l l; grind
  apply ((opFade e h d p l).scale (2*a*b)).equalAfter (a+b)
  intro x z; rw [layerRight u v z,h.scale (d.mul ((Pair.heat e).sec x))]

theorem tailFade (e : Exponential E) (m : Valid μ) (h : Good ws) (l : 0<s) :
    Fades (fun x => run ws (tail E μ x) s) := by
  simp only [tailOp e m h]
  apply mixFade (F:=fun a x => mix μ (fun b => run ws (layer E a b x) s)) m
  intro a u
  exact mixFade (F:=fun b x => run ws (layer E a b x) s) m (fun _ v => layerFade e h l u v)

theorem supply (hc : CompleteUnit R) (e : Exponential E) (m : Law μ) : Supply E μ := by
  refine ⟨e,m,?_,?_⟩
  · intro ws h s l a b u v z w
    have n := (((atomPair e).runPair h).first s).neg
    obtain ⟨x,g,i,y⟩ := LocalDer.root (v:=density μ) (a:=a) (b:=b) hc
      (tailSlope e m.valid h s) n (fun _ p => m.densityPos (lt_of_le_of_lt u p)) v (z.trans w.symm)
    change -run ws (atom E x) s=0 at y
    exact ⟨x,g,i,by grind⟩
  intro ws h s l a u z
  have n := (((atomPair e).runPair h).first s).neg
  obtain ⟨x,g,y⟩ := LocalDer.endRoot (v:=density μ) (a:=a) hc (tailSlope e m.valid h s)
    n (fun _ p => m.densityPos (lt_of_le_of_lt u p)) z (tailFade e m.valid h l)
  change -run ws (atom E x) s=0 at y
  exact ⟨x,g,by grind⟩

#print axioms supply
end Switch.BM

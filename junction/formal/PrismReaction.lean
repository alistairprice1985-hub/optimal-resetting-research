import PrismCenter
import PrismInner
import PrismQuiet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

variable (w₃ : Panel w₁ w₂ K b c d e T T₁ T₂ U V s' g' h' l' x' y')
include w₃

variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Panel.loud (hc : CompleteUnit R) (hk : 1≤K)
    (cut : 1024000*a^2=1) (q : Split K a Z B U (Witness.segment K S₀) M₀ D₀)
    (b₀ : 131072≤B) (n : 1≤N) (l : 2^tinyOrder N*c≤1)
    (u : 0<β) (y : 0<β*c) (e : β*c≤1)
    (i : β*operator (Witness.segment K S₀) M₀ (a^2)≤1)
    (j : β*operator (Witness.segment K S₀) M₀ (a^2)+β*c=1)
    (v : -(2^8192)≤operator (Witness.segment K S₀) (Moments.convolution U₀ Y₀) (a^2))
    (arm : ArmAt Y₀ (a^2)) (probe : ∀ i,Probe Y₀ i (a^2) X)
    (cost : 2048*a^2*X*B*(1+2^8192)<2^N) (small : 2*E≤1) :
    ¬Quiet (scaled (a^2) 1 (Witness.signal K β S₀ m)) N E := by
  intro h
  have p : 0<a^2 := by grind
  have m₀ := fun x hx => t₀.rest hc hk p₀ β (t:=x) hx
  have b := centerForce j y small (m₀ _ p) v h
  obtain ⟨f,g⟩ := w₃.tame t₀ p₀ hc hk cut q l u i b
  have d := fun n => segmentLadder hk (t₀.path n)
  have init := twinInit p cut f g n b₀ arm q.slow y e u i
  have s := h.small.up (show E≤B by grind)
  have r := q.wide hc p u i (by grind) d t₀.center N
  exact twinImpossible p f g q.slow y u probe (High.pow_nn (by grind) _) b cost
    ⟨p,by grind,d _,twinLadder _ _ (d _) (t₀.turn _) (q.ladder _) (t₀.arm _),
      signalLadder hk β (t₀.path _) (p₀.solution.2 _),
      innerLadder d t₀.center q.ladder _ _,
      fun x hx => innerLaw (m₀ x hx) _,init 0 (by omega),init 1 (by omega)⟩ s r

#print axioms Panel.loud

end Prism

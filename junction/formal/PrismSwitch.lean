import PrismDivision
import PrismPivot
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

theorem Panel.fastClose (hc : CompleteUnit R) (hk : 1≤K)
    (cut : 1024000*a^2=1) (q : Split K a Z B U (Witness.segment K S₀) M₀ D₀) (n : Nat) :
    ∃ C₀ : Table R,Small (scaled (a^2) 1 C₀) n 1 ∧
      CloseOne (a^2) n (scaled (a^2) 1 (clean C₀ U₀ D₀)) := by
  obtain ⟨hb,pc,i,_⟩ := p₀.solution.1.lengths
  have hl : b≤1 := by grind
  have h := (p₀.first.tower hc).2
  have g := (p₀.second.tower hc).2
  obtain ⟨C₀,d,r⟩ := (Tower.variableR.mul (h.arg hk)).mul ((Tower.const c⁻¹).mul (g.arg hk))
  obtain ⟨f,p,u⟩ := q.fast
  have hs : 0<a^2 := by grind
  have l := shapeEntire (N:=n) (s:=a^2) w₃.short.hol
  have m := (shapeEntire Bridge.Entire.id).mul (shapeEntire (N:=n) (s:=a^2) w₃.sine.hol)
  have t : Shape f (a^2) n := ⟨fun z v => (u z v).1 _⟩
  have v := ((shapeEntire w₃.cosine.hol).add (m.mul t)).mul l
  have j : Shape (fun z => z*h' z*l' z) (a^2) n := m.mul l
  refine ⟨C₀,(j.wide hc hs (r _) ?_ ?_).small hc hs,
    v.close hc hs (diffLadder (t₀.turn _) (multiply (r _) (q.ladder _))) ?_ ?_⟩
  · intro x hx
    dsimp only
    rw [w₃.sine.realAxis _ hx,w₃.short.realAxis _ hx,d _ hx]
    simp <;> grind
  · intro z hz
    dsimp only
    have e := Count.product (magNN _) (magNN _) hz (w₃.sine.two hb hl cut hz)
    rw [←magMul] at e
    have b' := nearTwo (w₃.short.one (Field.inv_mul_cancel (by grind)) cut hz) cut
    have := Count.product (magNN _) (magNN _) e b'
    rw [magMul]
    grind
  · intro x hx
    dsimp only
    rw [w₃.cosine.realAxis _ hx,w₃.sine.realAxis _ hx,w₃.short.realAxis _ hx,
      p _ hx,clean,t₀.turn0 _ hx,sideFactor,convZero,d _ hx]
    simp <;> grind
  intro z hz
  exact whisker cut hz (w₃.cosine.one (by grind) cut hz) (w₃.sine.two hb hl cut hz)
    (w₃.short.one (Field.inv_mul_cancel (by grind)) cut hz) (u z hz).2

#print axioms Panel.fastClose

end Prism

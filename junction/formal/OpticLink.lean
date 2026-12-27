import OpticPhase
import RegLeaf
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
variable {J : Tile R} {E w f g F G u' : R → R} {js : List (Tile R)} {K : R}
/-- Coordinate x is in units of b. Endpoints are immaterial. -/
def Fitted (B L : R) : List (Tile R) → (R → R) → Prop
  | [],w => ∀ x,0<x → x<L → w x=B*1024
  | J::js,w => 0≤J.len ∧ (∀ x,0<x → x<J.len → w x=B*J.σ x^2) ∧
    Fitted B L js (fun x => w (J.len+x))

theorem tailMatch (p : Edge w L r 0 f g) (h : Trace u' L K r F G) (j : g L=0)
    (i : ∀ x,0<x → x<L → w x=u' x) : g 0=G 0*f 0 := by
  obtain ⟨a,b,c⟩ := p.second
  obtain ⟨d,e,k⟩ := h.edge.second
  have hc := p.complete
  have t := (b.product h.edge.first hc).delta (e.product p.first hc) hc (le_refl _)
    (le_of_lt h.d.len) (le_refl _) (by
      intro x s t
      have a : Inside L x := ⟨le_of_lt s,le_of_lt t⟩
      unfold flux;rw [c x a,k x a,i x s t];grind)
  rw [h.origin,j,h.endpt] at t;grind
theorem oneTile (p : Edge w L r 0 f g) (h : J.len≤L)
    (i : ∀ x,0<x → x<J.len → w x=B*J.σ x^2) (k : r*B=l^2-1) :
    CP J.len (fun t => real (f t)) (fun t => real 0-real (-g t)) ∧
    CP J.len (fun t => real (-g t))
      (fun t => real (J.σ t^2)*(real 1-real l*real l)*real (f t)) := by
  have hc := p.complete
  obtain ⟨a,b,c⟩ := p.second
  constructor
  · apply (CP.scalar hc (p.first.restrict h)).change
    intro x _ _
    apply Bridge.ext <;> simp <;> grind
  have q : Pr J.len (fun t => -g t) (fun t => -1*a t) := by
    apply ((b.restrict h).scale hc (-1)).change
    intro _ _
    grind
  apply (CP.scalar hc q).change
  intro x j s
  rw [c x ⟨le_of_lt j,le_trans (le_of_lt s) h⟩,i x j s]
  have z := congrArg (fun y => y*(J.σ x^2*f x)) k
  dsimp only at z
  apply Bridge.ext <;> simp <;> grind
#print axioms oneTile
end Optical

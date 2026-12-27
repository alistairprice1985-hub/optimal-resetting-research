import MeshCoordinates
import MeshGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K) {A : R} {P n k : Nat}
def Grid (A : R) (P : Nat) (a b : R) (n : Nat) :=
  ∃ l u : Nat → R,
    (∀ i, i<n → 0≤l i ∧ l i<u i ∧ u i≤L ∧
      Bridge.BlockCell (u i-l i) (p.densityMass (l i) (u i)) A P) ∧
    ∀ F : R → R, partialSum (fun i => F (u i)-F (l i)) n=F b-F a

theorem joinGrid (d : p.Grid A P a b n) (e : p.Grid A P b c k) :
    p.Grid A P a c (n+k) := by
  obtain ⟨l,u,h,m⟩ := d
  obtain ⟨v,z,f,g⟩ := e
  refine ⟨Bridge.join n l v,Bridge.join n u z,?_,?_⟩
  · intro i hi
    by_cases q : i<n
    · simp only [Bridge.join,if_pos q]
      exact h _ q
    simp only [Bridge.join,if_neg q]
    exact f _ (by omega)
  intro F
  rw [show (fun i => F (Bridge.join n u z i)-F (Bridge.join n l v i))=
        Bridge.join n (fun i => F (u i)-F (l i)) (fun i => F (z i)-F (v i)) by
          funext i; unfold Bridge.join; split <;> rfl,
      Cells.concatenate,m F,g F]
  grind

noncomputable def coordinate (a b : R) (x : R) :=
  p.densityMass a b*x+(b-a)*(K⁻¹*I w x)

theorem coordInc (a b x y : R) :
    p.coordinate a b y-p.coordinate a b x=
    (y-x)*p.densityMass a b+p.densityMass x y*(b-a) := by
  unfold coordinate densityMass
  grind

theorem singleGrid (l : 0≤a) (u : a<b) (r : b≤L) (j : 0<P)
    (h : (b-a≤1) ∨ (b-a≤a ∧ a*p.densityMass a b≤A^2)) :
    p.Grid A P a b P := by
  have m := p.cellBounds l u r
  have d : 0<b-a := by grind
  have hc := p.complete
  have z := ((Pr.ident hc).scale hc (p.densityMass a b)).plus
    (((Pr.primitive p.speed.variation hc).scale hc K⁻¹).scale hc (b-a)) hc
  have monot : ∀ x y, a≤x → x<y → y≤b → p.coordinate a b x < p.coordinate a b y := by
    intro x y i k t
    have q := p.coordInc a b x y
    have := mul_pos (show 0<y-x by grind) m.1
    have := mul_pos (p.cellBounds (le_trans l i) k (le_trans t r)).1 d
    grind
  obtain ⟨t,q1,q2,eq⟩ := Cells.cuts (F:=p.coordinate a b) hc j l u r z monot
  refine ⟨t,fun i => t (i+1),?_,?_⟩
  · intro i y
    obtain ⟨v,w,e,g⟩ := eq i y
    have n := le_trans l v
    have f := le_trans e r
    refine ⟨n,w,f,by grind,le_of_lt (p.cellBounds n w f).1,_,_,d,m.1,?_,?_⟩
    · rw [p.coordInc,p.coordInc] at g
      grind
    rcases h with k|⟨v,x⟩
    · exact Or.inl ⟨k,m.2⟩
    have := mul_le_mul_of_nonneg_left x l
    exact Or.inr ⟨a,A^2*a,v,by grind,le_refl _⟩
  intro F
  rw [Cells.telescope,q1,q2]
#print axioms singleGrid
end Segment

end Short.RI

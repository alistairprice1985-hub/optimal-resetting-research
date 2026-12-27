import ArmAbs
import ArmAbsPeak
import Twin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open Prism.JunctionLink

/-- On a single homogeneous-arm medium the closed stationary count and
the well count are both sharp. All stationary points are simple.
The two wells, strictly away from the origin, have identical depth. -/
theorem sharp (hc:CompleteUnit R) :
    ∃ b p:R, b+b=1 ∧ Twin.Admissible p ∧ ∃ f, Twin.Physical hc b p f ∧
      ∃ M:Nat → R → R, Chain M ∧ (∀ r,0≤r → M 0 r=f r) ∧
      ∃ x z y:R, 0<x ∧ x<z ∧ z<y ∧ M 1 x=0 ∧ M 1 z=0 ∧ M 1 y=0 ∧
        f x=f y ∧ f x<f z ∧ f x<f 0 ∧
        (∀ t,0≤t → M 1 t=0 → (t=x ∨ t=z ∨ t=y) ∧ M 2 t≠0) ∧
        (∀ t,Global f t ↔ t=x ∨ t=y) ∧ (∀ t,Well f t ↔ t=x ∨ t=y) := by
  obtain ⟨b,p,e,j,f,d,_,g,h,x,z,y,l,a,c,u,v,w,r,s,k,q,_⟩ := Twin.coexist hc
  refine ⟨b,p,e,j,f,d,?_⟩
  obtain ⟨L,_,μ,o⟩ := d
  have i := homogeneous hc μ (fun _ _=>rfl) (fun _ _=>rfl) o
  obtain ⟨M,d,m,v₀⟩ := i.closed
  have e (t:R) (l:0<t) : M 1 t=g t :=
    (Prism.der (d 0)).unique (Prism.der h) (fun _ t=>m _ (le_of_lt t)) l
  have hx := (e _ l).trans u
  have hz := (e _ (lt_trans l a)).trans v
  have hy := (e _ (lt_trans (lt_trans l a) c)).trans w
  have fxy := le_antisymm (r.2 _ s.1) (s.2 _ r.1)
  have only (t:R) (b:Well f t) : t=x ∨ t=y := by
    apply Classical.byContradiction
    intro bad
    have o : [x,y,t].Nodup := by simp;grind
    have n := (i.wells o (by
      intro u j
      simp at j
      rcases j with rfl|rfl|rfl
      · exact r.well
      · exact s.well
      exact b)).1
    simp at n
  refine ⟨M,d,m,x,z,y,l,a,c,hx,hz,hy,fxy,q,k,saturated v₀ l a c hx hz hy,?_,?_⟩
  · intro t
    refine ⟨fun a=>only t a.well,?_⟩
    rintro (rfl|rfl)
    · exact r
    exact s
  intro t
  refine ⟨only t,?_⟩
  rintro (rfl|rfl)
  · exact r.well
  exact s.well
#print axioms sharp
end ArmAbs

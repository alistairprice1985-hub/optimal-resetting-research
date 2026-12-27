import HorizonRank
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
open Bridge DiskProof Moments
namespace Horizon
variable [Euclidean R] {μ ω : Nat → R}

open Short.Green
variable {P j : Nat}
variable (p : Short.RI.Segment ρ L K)

/-- Retain the sharp width-times-mass bound for the initial interval. -/
theorem narrowGrid (l : 0≤a) (u : a<b) (r : b≤L) (j : 0<P) (h : L≤1) :
    ∃ f g : Nat → R,
      (∀ i, i<P → 0≤f i ∧ f i<g i ∧ g i≤L ∧
        Bridge.BlockCell (g i-f i) (p.densityMass (f i) (g i)) L P ∧
        Count.Cell (g i-f i) (p.densityMass (f i) (g i)) L P) ∧
      ∀ F : R → R, Moments.partialSum (fun i => F (g i)-F (f i)) P=F b-F a := by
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

    have u := le_of_lt (p.cellBounds n w f).1
    have z := m.2
    rw [p.coordInc,p.coordInc] at g
    refine ⟨n,w,f,⟨by grind,u,_,_,d,m.1,?_,Or.inl ⟨by grind,z⟩⟩,by grind,u,_,_,d,m.1,?_,?_⟩
    · grind
    · have := mul_le_mul_of_nonneg_left z (le_of_lt d)
      have := YLow.product (le_of_lt d) (le_of_lt d) (show b-a≤L by grind) (show b-a≤L by grind)
      grind
    grind
  intro F
  rw [Cells.telescope,q1,q2]

theorem narrowLayout (l : L≤1) (z : 0<j) (n : Nat) :
    ∃ m, Cells.Layout m L j p.poles n j ∧ ∀ i,i<j → Count.Cell (m.len i) (m.mass i) L j := by
  obtain ⟨a,b,c,t⟩ := narrowGrid p (le_refl 0) p.len (le_refl _) z l
  obtain ⟨s,_,sq⟩ := DiskProof.positiveRoot p.complete p.bound
  refine ⟨p.physicalMesh n s a b,⟨fun _ i => (c _ i).2.2.2.1,fun _ _ => p.positionLinear _ _ _,?_,?_⟩,
    fun _ i => (c _ i).2.2.2.2⟩
  · intro v
    constructor
    · change Moments.partialSum (fun i => dot ρ (a i) (b i) (p.position v n) (p.position v n)) j=_
      unfold dot
      rw [t (J ρ _ _),p.gramMass,jzero p.complete p.speed.variation (le_of_lt p.len)]
      grind
    change Moments.partialSum (fun i => dot (fun _ => K) (a i) (b i)
      (p.velocity v n) (p.velocity v n)) j=_
    unfold dot
    rw [t (J (fun _ => K) _ _),p.gramSpeed,jzero p.complete (regularC K) (le_of_lt p.len)]
    grind
  intro v i h
  obtain ⟨o,l,u,_⟩ := c _ h
  exact p.cellTest (p.positionD v n) sq o l u


#print axioms narrowLayout
end Horizon

end Prism

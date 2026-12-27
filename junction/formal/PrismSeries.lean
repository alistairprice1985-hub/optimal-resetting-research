import PrismMatrix
import PrismCalc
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

variable {M₀ : R → Matrix R}

def values (U : High.Block R) : Matrix R := ⟨U.C.v,U.S.v,U.E.v,U.D.v⟩

theorem chooseBasis (hc : CompleteUnit R) (l : 0≤L) (v : Density L ρ) :
    ∃ M₀ : R → Matrix R, ∀ t,0<t → Basis L t ρ (M₀ t) := by
  classical
  refine ⟨fun t => if ht : 0<t then Classical.choose (Arbor.basis hc l v ht)
    else ⟨1,0,0,1⟩,?_⟩
  intro t ht
  simp only [dif_pos ht]
  exact Classical.choose_spec (Arbor.basis hc l v ht)

theorem matrices (hc : CompleteUnit R) (l : 0≤L) (v : Density L ρ)
    (p : ∀ t,0<t → Basis L t ρ (M₀ t)) :
    ∃ U V : R → Jet R, Realizes (coeff (kernel hc v).op (mono 0) L) U ∧
      Realizes (coeff (kernel hc v).op (mono 1) L) V ∧
      ∀ t,0<t → (U t).v=(M₀ t).C ∧ (V t).v=(M₀ t).S := by
  obtain ⟨C,S,a⟩ := regPair hc l v
  obtain ⟨U,h⟩ := (a.cos.entire (endpoint l)).realize hc
  obtain ⟨V,j⟩ := (a.sin.entire (endpoint l)).realize hc
  refine ⟨U,V,h,j,?_⟩
  intro t ht
  have e := le_of_lt ht
  obtain ⟨f,g,y,z,i,b,k,r⟩ := Short.RI.frame l a e
  have x := (forward (p _ ht) y v ht).1
  have w := (forward (p _ ht) z v ht).1
  rw [identify hc a.cos a.cos (endpoint l) h e,identify hc a.sin a.cos (endpoint l) j e]
  rw [i,k] at x
  rw [b,r] at w
  grind

theorem reverseCurve (hc : CompleteUnit R) (l : 0≤L) (v : Density L ρ)
    (p : ∀ t,0<t → Basis L t ρ (M₀ t)) :
    ∃ U : R → Jet R, JetCurve U ∧ ∀ t,0<t → (U t).v=(M₀ t).D := by
  obtain ⟨M,q⟩ := chooseBasis hc l (revDensity v)
  obtain ⟨U,_,h,_,r⟩ := matrices hc l (revDensity v) q
  exact ⟨U,curve h.curve,fun t h => ((r t h).1).trans (revC (p t h) (q t h) hc).1⟩

theorem constantCurve (x : R) : JetCurve (fun _ => ⟨x,0,0⟩) :=
  ⟨Moments.Der.const x,Moments.Der.const 0⟩

theorem rateCurve : JetCurve (fun t : R => ⟨t,1,0⟩) :=
  ⟨Moments.Der.id,Moments.Der.const 1⟩

#print axioms matrices

end Prism

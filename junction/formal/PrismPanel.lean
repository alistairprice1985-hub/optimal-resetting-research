import PrismChannel
import PrismSmall
import PrismTables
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

theorem Frame.rays (hc : CompleteUnit R) (p : Frame L ρ T φ) (k : 0<K) (m : L≤1)
    (u : ∀ x,Inside L x → ρ x≤K) (a : 0≤A) :
    ∃ f g,Ray K 1 1 (fun t => (T t).C) f ∧ Ray K A L (fun t => (T t).S) g := by
  let κ := kernel hc p.density
  obtain ⟨_,_,q⟩ := regPair hc p.length p.density
  obtain ⟨f,y⟩ := ray hc (q.cos.entire (endpoint p.length)) (p.cos hc p.density)
    (ratio (κ:=κ) u p.length m (by grind) (by
      simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind)) k zero_le_one
    (show coeff κ.op (mono 0) L 0=1 from Semiring.pow_zero _)
  obtain ⟨g,z⟩ := ray hc (q.sin.entire (endpoint p.length)) (p.sin hc p.density)
    (K:=K) (fun i => by
      have := ratio (n:=1) (κ:=κ) u p.length m (D:=6) (by grind) (by
        simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind) i
      have l := (q.sin.entire (endpoint p.length)).nn (i+1)
      change 0≤coeff κ.op (mono 1) L (i+1) at l
      change 2*coeff κ.op (mono 1) L (i+1)≤K*coeff κ.op (mono 1) L i
      grind) k a (show coeff κ.op (mono 1) L 0=L by change L^1=L; grind)
  exact ⟨_,_,y,z⟩

structure Panel (w₁ w₂ : R → R) (K b c d e : R) (T T₁ T₂ : R → High.Block R)
    (U V : R → Jet R) (s' g' h' l' x' y' : Map R) : Prop where
  path : Ray K 1 1 (fun t => (T t).S) s'
  cosine : Ray K 1 1 (fun t => (T₁ t).C) g'
  sine : Ray K 1 b (fun t => (T₁ t).S) h'
  short : Ray K c⁻¹ c (fun t => (T₂ t).S) l'
  back : Channel w₁ d K U x'
  side : Channel w₂ e K V y'

def turn (g' h' l' x' : Map R) : Map R := fun z => (g' z+z*h' z*x' z)*l' z
def extra (g' h' l' x' y' : Map R) : Map R := fun z => turn g' h' l' x' z*y' z

theorem Physical.panel (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) :
    ∃ s g h l x y,Panel w₁ w₂ K b c d e T T₁ T₂ U V s g h l x y := by
  have h := p₀.solution.1
  obtain ⟨a,v,j,_⟩ := h.lengths
  have z := h.ceiling.1
  obtain ⟨_,s,_,t⟩ := p₀.path.rays hc k (le_refl _) z zero_le_one
  obtain ⟨g,h,u,w⟩ := p₀.first.rays hc k (by grind)
    (fun _ e => z _ ⟨e.1,by have := e.2; grind⟩) zero_le_one
  obtain ⟨_,l,_,o⟩ := p₀.second.rays hc k (by grind)
    (fun _ e => z _ ⟨by have := e.1; grind,by have := e.2; grind⟩) (le_of_lt (inv_pos_iff.mpr v))
  obtain ⟨x,y⟩ := channel p₀.behind k
  obtain ⟨f,i⟩ := channel p₀.other k
  exact ⟨_,_,_,_,_,_,t,u,w,o,y,i⟩

#print axioms Physical.panel

end Prism

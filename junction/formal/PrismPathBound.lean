import PrismPolynomial
import PrismSeed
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem sectionGrowth (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (h : L≤1) (k : ∀ x,Inside L x → ρ x≤K) (hr : 0<r)
    (hs : 0<s) (w : s≤r) (e : 2*K*s≤1) (j : φ r≤3)
    (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (v : t≤A*s) :
    (0≤(T t).C.v ∧ (T t).C.v≤2^68*A^4) ∧ (0≤(T t).S.v ∧ (T t).S.v≤2^68*A^4) := by
  have o := (p.valid hc hr).bounds (le_of_lt hr)
  obtain ⟨_,i,_,b⟩ := p.near hc h k (le_of_lt hs) e
  have z := p.polynomial hc hr hs w o.chi o.shi (by grind) (by grind)
    (by grind) (by grind) l q a₁ v
  exact ⟨⟨((p.cos hc p.density).signs _ l).2.1,z.1⟩,⟨((p.sin hc p.density).signs _ l).2.1,z.2⟩⟩

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.through (hc : CompleteUnit R) (hr : 0<r)
    (hs : 0<s) (w : s≤r) (e' : 2*K*s≤1) (j : 2*(φ₁ r+φ₂ r)=3)
    (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (v : t≤A*s) :
    (T t).C.v≤2^68*A^4 ∧ (T t).S.v≤2^68*A^4 := by
  have u := High.path (le_of_lt hr) (p₀.first.valid hc hr) (p₀.second.valid hc hr)
  obtain ⟨m,n,z⟩ := combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path hr
  obtain ⟨_,i,_,b⟩ := p₀.path.near hc (le_refl _) p₀.solution.1.ceiling.1 (le_of_lt hs) e'
  apply p₀.path.polynomial hc hr hs w (a:=φ₁ r+φ₂ r+2) (b:=φ₁ r+φ₂ r+1) _ _
    (by grind) (by grind) (by grind) (by grind) l q a₁ v
  · unfold High.AtMost; rw [m,n]; exact u.cu
  rw [z]; exact u.su

theorem Physical.split (hc : CompleteUnit R) (hr : 0<r)
    (hs : 0<s) (w : s≤r) (e' : 2*K*s≤1) (j : 2*(φ₁ r+φ₂ r)=3)
    (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (v : t≤A*s) :
    (High.via (T₁ t) (T₂ t)).v≤(2^68*A^4)^2 ∧
    (High.both (T₁ t) (T₂ t)).v≤(2^68*A^4)^2 := by
  have h := p₀.solution.1
  obtain ⟨a,g,m,_⟩ := h.lengths
  have z := h.ceiling.1
  have := p₀.first.nonneg hc hr
  have := p₀.second.nonneg hc hr
  obtain ⟨i,u⟩ := sectionGrowth p₀.first hc (by grind)
    (fun _ e => z _ ⟨e.1,by have := e.2; grind⟩) hr hs w e' (by grind) l q a₁ v
  have y := (sectionGrowth p₀.second hc (by grind)
    (fun _ e => z _ ⟨by have := e.1; grind,by have := e.2; grind⟩) hr hs w e'
      (by grind) l q a₁ v).2
  rw [show (2^68*A^4)^2=(2^68*A^4)*(2^68*A^4) by grind]
  exact ⟨YLow.product i.1 y.1 i.2 y.2,YLow.product u.1 y.1 u.2 y.2⟩

end Prism

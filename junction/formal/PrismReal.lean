import PrismTransfer
import PrismRates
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

structure Physical (w₀ w₁ w₂ : R → R) (b c d e K : R) (m : Nat → R → R)
    (T T₁ T₂ : R → High.Block R) (φ φ₁ φ₂ : R → R) (U V P : R → Jet R) : Prop where
  solution : Solution w₀ w₁ w₂ b c d e K m
  path : Frame 1 w₀ T φ
  first : Frame b w₀ T₁ φ₁
  second : Frame c (fun t => w₀ (b+t)) T₂ φ₂
  behind : Load d K w₁ U
  other : Load e K w₂ V
  offset : ∀ (hc : CompleteUnit R) (v : Density 1 w₀),
    Realizes (shift (coeff (kernel hc v).op (mono 0) 1)) P
  law : ∀ r,0<r → 0<(P r).v ∧ (High.fullC (T₁ r) (T₂ r)).v=1+r*(P r).v ∧
    (High.fullC (T₁ r) (T₂ r)).d=(P r).v+r*(P r).d
  jets : ∀ r,0<r → Bridge.jet m r = YLow.mean r (P r) (High.fullS (T₁ r) (T₂ r))
    (High.via (T₁ r) (T₂ r)) (High.both (T₁ r) (T₂ r)) (U r) (V r)

theorem build (hc : CompleteUnit R) (h : Solution w₀ w₁ w₂ b c d e K m) :
    ∃ T T₁ T₂ φ φ₁ φ₂ U V P, Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P := by
  obtain ⟨x,y,z⟩ := h.1.floor
  obtain ⟨_,y₁,z₁⟩ := h.1.ceiling
  obtain ⟨u,v,i,j,k⟩ := h.1.lengths
  obtain ⟨T,φ,t⟩ := make hc zero_le_one x
  obtain ⟨T₁,φ₁,p⟩ := make hc u (part x (by grind))
  obtain ⟨T₂,φ₂,q⟩ := make hc (le_of_lt v) (tail x u i)
  obtain ⟨U,a⟩ := loads hc j y y₁
  obtain ⟨V,g⟩ := loads hc k z z₁
  obtain ⟨P,r,l⟩ := t.offset hc
  have eq := fun s (hs : 0<s) =>
    ((combine hc i p q t hs).1.symm.trans (l s hs).2.1)
  exact ⟨T,T₁,T₂,φ,φ₁,φ₂,U,V,P,h,t,p,q,a,g,fun _ _ => r,
    fun s hs => ⟨(l s hs).1,eq s hs,(combine hc i p q t hs).2.1.symm.trans (l s hs).2.2⟩,
    fun _ hs => transferJets hc h p q a g (curve r.curve) eq hs⟩

variable (f₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include f₀

theorem Physical.axis (hc : CompleteUnit R) (hr : 0<r) :
    AxisData w₀ w₁ w₂ b c d e K m r (φ₁ r+φ₂ r) := by
  obtain ⟨a,g,h⟩ := f₀.law r hr
  exact ⟨φ₁ r,φ₂ r,T₁ r,T₂ r,P r,U r,V r,f₀.first.block hc hr,
    f₀.second.axis hc hr,rfl,a,g,h,f₀.behind.actual _ hr,f₀.other.actual _ hr,f₀.jets _ hr⟩

theorem Physical.high (hc : CompleteUnit R) (k : 1≤K) :
    ∃ r,0<r ∧ 1≤K*r ∧ r≤288 ∧ 2*(φ₁ r+φ₂ r)=3 ∧
      ∀ s,r≤s → 0<m 0 s ∧ m 0 s≤2*s*(-m 1 s) ∧ 0< -m 1 s := by
  have h := f₀.solution.1
  obtain ⟨r,p,l,u,v,j⟩ := crossing hc k h.lengths.2.2.1 h.ceiling.1 f₀.first f₀.second
  refine ⟨r,p,l,u,v,?_⟩
  intro t ht
  have y := lt_of_lt_of_le p ht
  exact High.anchor y (((h.transfer hc (f₀.axis hc y) y).realData y).transfer y) (j _ ht)

#print axioms Physical.high

end Prism

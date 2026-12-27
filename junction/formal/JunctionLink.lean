import JunctionLinkReport
import HorizonMain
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
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

variable {hc : CompleteUnit R} {g₀ : Medium w₀ w₁ w₂ b c d e K} {l : List R}

/-- Explicit fourth-power budgets for the one-side and short-side estimates. -/
def budget (K : R) (k : Nat) : R :=
  1000000000000000*200000^12*K*(1+(k:R))^2

def compactBudget (K L : R) : R := 4000000*200000^4*(1+K*L^2)

theorem oneSide (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (l : Allowed d K k ∨ Allowed e K k) : StationaryCount g hc (budget K k) :=
  fun _ _ _ roots => Horizon.oneSide hc g l roots

theorem short (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (l : d≤L ∨ e≤L) (u : L≤1) : StationaryCount g hc (compactBudget K L) :=
  fun _ _ _ roots => Horizon.short hc g l u roots

theorem budgetExists (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K) :
    ∃ k : Nat,K≤((2:R)^k)^2 := by
  have v := g.bound
  obtain ⟨k,i,_⟩ := DiskProof.stepCount hc (zero_lt_one (R:=R)) (show 0<K by grind)
  have q := DiskProof.powLinear (R:=R) k
  have := sq_nonneg (a:=(2:R)^k-1)
  exact ⟨k,by grind⟩

/-- All conclusions hold for one rate curve. The expectation statement
    is conditional on each individual stopped law, with no assumptions
    on how those laws vary as the rate changes. -/
structure Result (g : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R) (f : R → R) : Prop where
  spatial : ∀ r,0≤r → ∀ x,Mean w₀ w₁ w₂ b c d e r x ↔ x=f r
  occupation : ∀ r,0≤r → ∀ Q,Occ.Law w₀ w₁ w₂ b c d e r Q →
    ∀ x,Occ.Expected Q x ↔ x=f r
  positive : ∀ r,0<r → f r=g.meanTable hc 0 r
  smooth : ∃ F : R → Jet R,Curve F ∧ ∀ r,0≤r → f r=val F r
  grows : ∀ r,0≤r → r≤24*f r
  attained : ∃ x,Global f x
  uniform : ∃ k : Nat,K≤(2^k)^2 ∧ Report f (budget K k)
  side : ∀ k,Allowed d K k ∨ Allowed e K k → Report f (budget K k)
  small : ∀ L,d≤L ∨ e≤L → L≤1 → Report f (compactBudget K L)

theorem CurveData.result (p : CurveData g₀ hc F₀) (v : ∀ x,0≤x → f x=val F₀ x) :
    Result g₀ hc f := by
  obtain ⟨k,y⟩ := budgetExists hc g₀
  have q := p.report (oneSide hc g₀ (Or.inl (Or.inr y))) v
  refine ⟨?_,?_,?_,⟨F₀,p.curve,v⟩,?_,q.attained,⟨k,y,q⟩,
    fun k l => p.report (oneSide hc g₀ l) v,
    fun L l u => p.report (short hc g₀ l u) v⟩
  · intro r z x; rw [v _ z]; exact p.spatial _ z x
  · intro r z Q h x; rw [v _ z]; exact p.law z h
  · intro r z; exact (v _ (le_of_lt z)).trans (p.table r z)
  intro r z; rw [v _ z]; exact p.grows _ z

theorem complete (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K) :
    ∃ f : R → R,Result g hc f := by
  obtain ⟨F,p⟩ := physical hc g
  exact ⟨val F,p.result (fun _ _ => rfl)⟩

theorem ofSpatial (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (q : ∀ r,0≤r → Mean w₀ w₁ w₂ b c d e r (f r)) : Result g hc f := by
  obtain ⟨_,p⟩ := physical hc g
  exact p.result (fun r z => (p.spatial r z _).mp (q r z))

theorem ofExpected (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (law : ∀ r,0≤r → Occ.Law w₀ w₁ w₂ b c d e r (Q₀ r))
    (q : ∀ r,0≤r → Occ.Expected (Q₀ r) (f r)) : Result g hc f := by
  obtain ⟨_,p⟩ := physical hc g
  exact p.result (fun r z => (p.law z (law r z)).mp (q r z))

#print axioms complete
#print axioms ofSpatial
#print axioms ofExpected
end JunctionLink

end Prism

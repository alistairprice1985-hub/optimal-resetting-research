import JunctionLinkCatalog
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

def StationaryCount (g : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R) (B : R) :=
  ∀ n t τ,Moments.Roots (Moments.Stationary (g.meanTable hc)) n t τ → (n:R)^4≤B

/-- A complete catalog in each case, plus bounds for arbitrary
    finite lists in any order. The global minimum is attained. -/
structure Report (f : R → R) (B : R) : Prop where
  attained : ∃ x,Global f x
  wells : Counts (Well f) B
  optima : Counts (Global f) B
  allWells : Catalog (Well f) B
  allOptima : Catalog (Global f) B

theorem Report.localBound (p : Report f B) (h : l.Nodup)
    (s : ∀ x,x∈l → 0≤x ∧ LocalMinimum f x) : (required l:R)^4≤B :=
  p.wells l h (fun x j => openWell (s x j).1 (s x j).2)

theorem CurveData.report (p : CurveData g₀ hc F₀)
    (h : StationaryCount g₀ hc B) (v : ∀ x,0≤x → f x=val F₀ x) :
    Report f B := by
  have a : ∃ x,Global f x := by
    obtain ⟨x,i,q⟩ := p.attain
    exact ⟨x,i,fun y j => by rw [v _ i,v _ j]; exact q y j⟩
  have b : Counts (Well f) B := by
    intro l o z
    have u (x : R) (j : x∈l) : Well (val F₀) x := by
      obtain ⟨i,δ,k,w⟩ := z x j
      refine ⟨i,δ,k,?_⟩
      intro y q t s
      rw [←v _ i,←v _ q]
      exact w y q t s
    obtain ⟨t,τ,r⟩ := p.wellRoots o u
    exact h _ _ _ r
  have c : Counts (Global f) B := fun l o d => b l o (fun x j => (d x j).well)
  obtain ⟨x,u⟩ := a
  exact ⟨⟨x,u⟩,b,c,b.catalog hc ⟨x,u.well⟩,c.catalog hc ⟨x,u⟩⟩

theorem spatial (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (h : StationaryCount g hc B)
    (q : ∀ r,0≤r → Mean w₀ w₁ w₂ b c d e r (f r)) : Report f B := by
  obtain ⟨_,p⟩ := physical hc g
  exact p.report h (fun r z => (p.spatial r z _).mp (q r z))

theorem occupation (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (h : StationaryCount g hc B)
    (law : ∀ r,0≤r → Occ.Law w₀ w₁ w₂ b c d e r (Q₀ r)) :
    ∃ f : R → R, Report f B ∧ (∀ r,0≤r → ∀ x,Occ.Expected (Q₀ r) x ↔ x=f r) ∧
      (∀ r,0≤r → ∀ x,Mean w₀ w₁ w₂ b c d e r x ↔ x=f r) ∧
      (∀ r,0<r → f r=g.meanTable hc 0 r) := by
  obtain ⟨_,p⟩ := physical hc g
  exact ⟨_,p.report h (fun _ _ => rfl),fun r z _ => p.law z (law r z),p.spatial,p.table⟩

#print axioms CurveData.report
#print axioms spatial
#print axioms occupation
end JunctionLink

end Prism

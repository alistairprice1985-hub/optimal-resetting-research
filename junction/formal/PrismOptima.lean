import PrismStationary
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

variable {τ : Nat → R}

def LocalMinimum (f : R → R) (x : R) :=
  ∃ a b, a<x ∧ x<b ∧ ∀ y,0≤y → a≤y → y≤b → f x≤f y

theorem LocalMinimum.zero (p : LocalMinimum f x) (h : 0<x)
    (d : Moments.Der f g) : g x=0 := by
  obtain ⟨a,b,i,j,v⟩ := p
  obtain ⟨δ,e,r,s⟩ := smaller h (show 0<x-a by grind)
  exact d.interior (by grind : 0<x-δ) (by grind) j (fun y l u => v y (by grind) (by grind) u)

/-- The value at zero is unrestricted. Dropping the first minimum leaves a
    positive list even when that first point is the zero-rate endpoint. -/
theorem minimaRoots (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (y : ∀ t,0<t → f t=g.meanTable hc 0 t)
    (l : ∀ i,i≤n → 0≤τ i ∧ LocalMinimum f (τ i))
    (u : ∀ i j,i<j → j≤n → τ i<τ j) :
    Moments.Roots (Moments.Stationary (g.meanTable hc)) n (τ n) (fun i => τ (i+1)) := by
  have pos : ∀ i,i<n → 0<τ (i+1) :=
    fun i hi => lt_of_le_of_lt (l 0 (by omega)).1 (u 0 _ (by omega) (by omega))
  have der : Moments.Der f (fun x => -g.meanTable hc 1 x) :=
    derOf (curveJet ((g.solved hc).2 2)).first y (fun _ _ => rfl)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    refine ⟨pos _ hi,?_⟩
    dsimp
    by_cases a : i+1=n
    · rw [a]; exact le_refl _
    exact le_of_lt (u _ _ (by omega) (by omega))
  · intro i j ij hj
    by_cases a : i=j
    · rw [a]; exact le_refl _
    exact le_of_lt (u (i+1) (j+1) (by omega) (by omega))
  intro i j ij hj e
  have a : i=j := by
    by_cases a : i=j
    · exact a
    have := u (i+1) (j+1) (by omega) (by omega)
    grind
  subst j
  rw [Nat.sub_self]
  have b := (l (i+1) (by omega)).2.zero (pos _ hj) der
  change g.meanTable hc 1 (τ (i+1))=0
  grind

theorem minima (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (i : Allowed d K k) (j : Allowed e K k)
    (y : ∀ t,0<t → f t=g.meanTable hc 0 t)
    (l : ∀ i,i≤n → 0≤τ i ∧ LocalMinimum f (τ i))
    (u : ∀ i j,i<j → j≤n → τ i<τ j) :
    (n:R)^4 ≤ 1000000000000000*16004^12*K*(1+(k:R))^2 :=
  stationary hc g i j (minimaRoots hc g y l u)

#print axioms minima

end Prism

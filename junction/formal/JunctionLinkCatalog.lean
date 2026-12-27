import JunctionLinkRoots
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

/-- Bound applying to every finite list in an arbitrary predicate. -/
def Counts (p : R → Prop) (B : R) :=
  ∀ l : List R,l.Nodup → (∀ x,x∈l → p x) → (required l:R)^4≤B

def Catalog (p : R → Prop) (B : R) :=
  ∃ l : List R,l≠[] ∧ l.Pairwise (· < ·) ∧ (∀ x,x∈l ↔ p x) ∧ (required l:R)^4≤B

theorem exhausted {p : R → Prop} (n : Nat)
    (bound : ∀ l : List R,l.Nodup → (∀ x,x∈l → p x) → l.length<n)
    (l : List R) (o : l.Nodup) (d : ∀ x,x∈l → p x) :
    ∃ v : List R,v.Nodup ∧ ∀ x,x∈v ↔ p x := by
  suffices h : ∀ k : Nat,∀ l : List R,l.Nodup → (∀ x,x∈l → p x) →
      n≤l.length+k → ∃ v : List R,v.Nodup ∧ ∀ x,x∈v ↔ p x from h n l o d (by omega)
  intro k
  induction k with
  | zero => intro l o d a; have := bound l o d; omega
  | succ k ih =>
    intro l o d a
    by_cases g : ∀ x,p x → x∈l
    · exact ⟨l,o,fun x => ⟨d x,g x⟩⟩
    have i : ∃ x,p x ∧ x∉l := by
      apply Classical.byContradiction
      intro q
      apply g
      intro x a
      exact Classical.byContradiction (fun z => q ⟨x,a,z⟩)
    obtain ⟨x,h,j⟩ := i
    refine ih (x::l) (List.nodup_cons.mpr ⟨j,o⟩) ?_ (by rw [List.length_cons]; omega)
    intro t z
    rcases List.mem_cons.mp z with rfl|u
    · exact h
    exact d _ u

theorem Counts.catalog {p : R → Prop} (h : Counts p B) (hc : CompleteUnit R)
    (a : ∃ x,p x) : Catalog p B := by
  obtain ⟨x,hx⟩ := a
  have b := h [] List.nodup_nil (by simp)
  have q : 0≤B := le_trans (High.pow_nn (Moments.cast_nn _) 4) b
  obtain ⟨n,i,_⟩ := DiskProof.stepCount hc (zero_lt_one (R:=R)) (show 0<B+1 by grind)
  rw [Semiring.mul_one] at i
  have s (l : List R) (e : l.Nodup) (o : ∀ x,x∈l → p x) : l.length<n+2 := by
    by_cases u : l.length<n+2
    · exact u
    have v : n≤required l := by unfold required; split <;> omega
    have j := natCast_le_natCast_of_le (R:=R) _ _ v
    have y := h l e o
    have d := mul_pos (show 0<(required l:R)-1 by grind) (show 0<(required l:R)+1 by grind)
    have g := mul_pos (show 0<(required l:R)^2-1 by grind) (show 0<(required l:R)^2+1 by grind)
    have r := mul_pos (show 0<(required l:R) by grind) (show 0<(required l:R)-1 by grind)
    have := mul_pos (show 0<(required l:R)^2 by grind) (show 0<(required l:R)^2-1 by grind)
    grind
  obtain ⟨v,z,y⟩ := exhausted (n+2) s [] List.nodup_nil (by simp)
  obtain ⟨l,o,f⟩ := sortRates z
  have j (x : R) : x∈l ↔ p x := o.mem_iff.trans (y x)
  refine ⟨l,?_,f,j,h l (o.symm.nodup z) (fun _ => (j _).mp)⟩
  intro e
  have := (j x).mpr hx
  rw [e] at this; contradiction

#print axioms Counts.catalog
end JunctionLink

end Prism

import JunctionLinkLists
import JunctionLinkInterleave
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

/-- Number of positive stationary points forced by a finite list of
    minima. At zero the right derivative need not vanish. -/
noncomputable def required (l : List R) : Nat := by
  classical
  exact if (0:R) ∈ l then 2*l.length-2 else 2*l.length-1

theorem CurveData.wellRoots (p : CurveData g₀ hc F₀) (h : l.Nodup)
    (w : ∀ x,x∈l → Well (val F₀) x) :
    ∃ t τ,Moments.Roots (Moments.Stationary (g₀.meanTable hc)) (required l) t τ := by
  have d : Moments.Der (val F₀) (fun x => -g₀.meanTable hc 1 x) :=
    derOf (curveJet ((g₀.solved hc).2 2)).first p.table (fun _ _ => rfl)
  obtain ⟨s,a,o⟩ := sortRates h
  have e := a.length_eq
  cases s with
  | nil =>
    rw [show required l=0 by unfold required; rw [←e,List.length_nil]; split <;> omega]
    exact listRoots (l:=[]) List.Pairwise.nil (by simp)
  | cons x xs =>
    have u (y : R) (j : y∈x::xs) : Well (val F₀) y := w _ (a.mem_iff.mp j)
    have r := u x (by simp)
    have h := r.1
    obtain ⟨v,y,m,b⟩ := interleave hc p.curve.diff d o u
    have z (t : R) (j : t∈v) : 0<t ∧ g₀.meanTable hc 1 t=0 :=
      ⟨lt_of_le_of_lt h (b t j).1,(b t j).2⟩
    rw [List.length_cons] at e
    by_cases g : (0:R)∈l
    · rw [show required l=v.length by unfold required; rw [if_pos g]; omega]
      exact listRoots m z
    have i : 0<x := by
      have c : x≠0 := fun e => g (a.mem_iff.mp (by rw [e]; simp))
      grind
    rw [show required l=(x::v).length by unfold required; rw [if_neg g,List.length_cons]; omega]
    refine listRoots (List.Pairwise.cons (fun _ j => (b _ j).1) m) ?_
    intro t j
    rcases List.mem_cons.mp j with rfl|j'
    · have := (closedWell r).zero i d
      exact ⟨i,by grind⟩
    exact z _ j'

#print axioms CurveData.wellRoots
end JunctionLink

end Prism

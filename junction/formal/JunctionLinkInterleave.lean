import JunctionLinkValley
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

/-- n+1 distinct nonnegative local minima force 2n distinct positive
    stationary points even if a plateau separates consecutive minima. -/
theorem interleave (hc : CompleteUnit R) (h : Short.D f g) (d : Moments.Der f (fun x => -u x))
    {l : List R} (o : (x::l).Pairwise (· < ·)) (w : ∀ y,y∈x::l → Well f y) :
    ∃ v : List R,v.length=2*l.length ∧ v.Pairwise (· < ·) ∧
      ∀ t,t∈v → x<t ∧ u t=0 := by
  induction l generalizing x with
  | nil => exact ⟨[],rfl,List.Pairwise.nil,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k⟩ := List.pairwise_cons.mp o
    have a := w x (by simp)
    have b := w y (by simp)
    have i := j y (by simp)
    obtain ⟨v,e,p,z⟩ := ih k (fun t m => w t (List.mem_cons_of_mem _ m))
    obtain ⟨s,r,t,m⟩ := crest hc h d a b i
    have q : u y=0 := by
      have := (closedWell b).zero (lt_of_le_of_lt a.1 i) d
      grind
    refine ⟨s::y::v,by simp only [List.length_cons]; omega,?_,?_⟩
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun a b => (z a b).1) p)
      intro t' h'
      rcases List.mem_cons.mp h' with rfl|l'
      · exact t
      exact lt_trans t (z _ l').1
    intro a b
    rcases List.mem_cons.mp b with rfl|b'
    · exact ⟨r,m⟩
    rcases List.mem_cons.mp b' with rfl|c
    · exact ⟨i,q⟩
    exact ⟨lt_trans i (z _ c).1,(z _ c).2⟩

#print axioms interleave
end JunctionLink

end Prism

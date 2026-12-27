import ArmAbsReport
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

theorem excluded (r:Report m 3) (l:0≤a) (x:a≤b) (y:b≤c) (z:c≤d)
    (s:a<c) (t:b<d) (u:m 1 a=0) (v:m 1 b=0) (w:m 1 c=0) (h:m 1 d=0)
    (i:a=b → m 2 a=0) (j:b=c → m 2 b=0) (k:c=d → m 2 c=0) : False := by
  let F := fun n:Nat=>if n=0 then a else if n=1 then b else if n=2 then c else d
  have o : Ground (Stationary m) 4 d F := by
    constructor
    · intro n p
      unfold F;split <;> grind
    · intro n k l p
      unfold F;grind
    intro n k l p
    have an : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    have ak : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases an with rfl|rfl|rfl|rfl <;> rcases ak with rfl|rfl|rfl|rfl <;>
      simp [F,Stationary] <;> grind
  have := r o;omega

theorem saturated (r:Report m 3) (l:0<x) (a:x<z) (b:z<y)
    (u:m 1 x=0) (v:m 1 z=0) (w:m 1 y=0) :
    ∀ t,0≤t → m 1 t=0 → (t=x ∨ t=z ∨ t=y) ∧ m 2 t≠0 := by
  intro t h e
  have s : t=x ∨ t=z ∨ t=y := by
    apply Classical.byContradiction;intro bad
    by_cases p : t<x
    · exact excluded r h (le_of_lt p) (le_of_lt a) (le_of_lt b) (lt_trans p a)
        (lt_trans a b) e u v w (by grind) (by grind) (by grind)
    by_cases q : t<z
    · exact excluded r (le_of_lt l) (by grind) (le_of_lt q) (le_of_lt b) a
        (lt_trans q b) u e v w (by grind) (by grind) (by grind)
    by_cases j : t<y
    · exact excluded r (le_of_lt l) (le_of_lt a) (by grind) (le_of_lt j) (by grind)
        b u v e w (by grind) (by grind) (by grind)
    exact excluded r (le_of_lt l) (le_of_lt a) (le_of_lt b) (by grind) (lt_trans a b)
      (by grind) u v w e (by grind) (by grind) (by grind)
  refine ⟨s,?_⟩
  intro k
  rcases s with p|p|p
  · subst t
    exact excluded r (le_of_lt l) (le_refl _) (le_of_lt a) (le_of_lt b) a
      (lt_trans a b) u u v w (fun _=>k) (by grind) (by grind)
  · subst t
    exact excluded r (le_of_lt l) (le_of_lt a) (le_refl _) (le_of_lt b) a
      b u v v w (by grind) (fun _=>k) (by grind)
  subst t
  exact excluded r (le_of_lt l) (le_of_lt a) (le_of_lt b) (le_refl _) (lt_trans a b)
    b u v w w (by grind) (by grind) (fun _=>k)
#print axioms saturated
end ArmAbs

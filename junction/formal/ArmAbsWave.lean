import VariationCross
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ : Nat → R → R} {ℓ : Nat → Nat}

open Variation

/-- A weak sign pattern at ordered, possibly coincident points in a
derivative chain. Each successive sample uses the next derivative. -/
def Wave (U : Nat → R → R) (i n : Nat) (t : R) (F : Nat → R) :=
  (∀ j,j<n → 0≤F j) ∧ (∀ j,j+1<n → F j≤F (j+1)) ∧
    ∀ j,j<n → 0≤((-1:R)^j*t)*U (i+j) (F j)

def Pattern (U : Nat → R) (i n : Nat) (t : R) (ℓ : Nat → Nat) :=
  (∀ j,j<n → i≤ℓ j) ∧ (∀ j,j+1<n → ℓ j<ℓ (j+1)) ∧
    ∀ j,j<n → 0≤((-1:R)^j*t)*U (ℓ j)

theorem gap (hc : CompleteUnit R) (d : Smooth X₀ Y₀)
    (l : 0≤x) (j : x<y) (u : t*osc X₀ Y₀ i x≤t*osc X₀ Y₀ i y) :
    ∃ z, x<z ∧ z<y ∧ 0≤t*osc X₀ Y₀ (i+1) z := by
  apply Classical.byContradiction
  intro bad
  have a := ((D.const (-t)).mul (d.rate i)).strict hc l j (by
    intro z a b
    have w : t*osc X₀ Y₀ (i+1) z<0 := by
      by_cases h : 0≤t*osc X₀ Y₀ (i+1) z
      · exact False.elim (bad ⟨z,a,b,h⟩)
      grind
    have := mul_neg_of_pos_of_neg (d.grow i (x:=z) (by grind)) w
    grind)
  grind

theorem slide (hc : CompleteUnit R) (d : Smooth X₀ Y₀)
    (h₀ : Wave (osc X₀ Y₀) i n t F) (s₀ : t*osc X₀ Y₀ i 0<0) :
    ∃ G, Wave (osc X₀ Y₀) (i+1) n t G := by
  -- Select the witnesses successively, keeping the earlier choices.
  have all (m:Nat) (a : m≤n) : ∃ G, Wave (osc X₀ Y₀) (i+1) m t G ∧ ∀ j,j<m → G j<F j := by
    induction m with
    | zero => exact ⟨F,⟨by intros;omega,by intros;omega,by intros;omega⟩,by intros;omega⟩
    | succ m ih =>
      obtain ⟨G,l,v⟩ := ih (by omega)
      have e : ∃ z, 0≤z ∧ z<F m ∧ 0≤((-1:R)^m*t)*osc X₀ Y₀ (i+1+m) z ∧
          ∀ j,j+1=m → G j≤z := by
        cases m with
        | zero =>
          have h := h₀.2.2 0 a
          rw [Semiring.pow_zero,Semiring.one_mul] at h
          have l := h₀.1 0 a
          obtain ⟨z,p,q,w⟩ := gap hc d (i:=i) (t:=t) (le_refl _)
            (y:=F 0) (by grind) (by grind)
          rw [Semiring.pow_zero,Semiring.one_mul]
          exact ⟨z,le_of_lt p,q,w,by intros;omega⟩
        | succ j =>
          have p := l.1 j (by omega)
          have b := lt_of_lt_of_le (v j (by omega)) (h₀.2.1 j a)
          have r := l.2.2 j (by omega)
          have h := h₀.2.2 (j+1) a
          rw [show i+(j+1)=i+1+j by omega,Semiring.pow_succ] at h
          obtain ⟨z,k,q,w⟩ := gap hc d (i:=i+1+j) (t:=(-1:R)^(j+1)*t) p b
            (by rw [Semiring.pow_succ];grind)
          exact ⟨z,le_trans p (le_of_lt k),q,w,fun j' e => by rw [show j'=j by omega];exact le_of_lt k⟩
      obtain ⟨z,h,c,w,r⟩ := e
      refine ⟨fun j => if j=m then z else G j,⟨?_,?_,?_⟩,?_⟩
      · intro j u;dsimp only;split
        · exact h
        · exact l.1 _ (by omega)
      · intro j u;dsimp only;rw [if_neg (by omega : j≠m)];split
        · exact r _ (by omega)
        · exact l.2.1 _ (by omega)
      · intro j u;dsimp only;split
        · subst j;exact w
        · exact l.2.2 _ (by omega)
      · intro j u;dsimp only;split
        · subst j;exact c
        · exact v _ (by omega)
  obtain ⟨G,w,_⟩ := all n (le_refl _)
  exact ⟨G,w⟩
end ArmAbs

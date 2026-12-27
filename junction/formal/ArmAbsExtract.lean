import ArmAbsWave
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

def Stops (U:Nat → R → R) (k:Nat) :=
  ∀ i,k≤i → ∀ x,0≤x → ∀ t:R, t*U i 0<0 → t*U i x<0

theorem extract (hc : CompleteUnit R) (d : Smooth X₀ Y₀)
    (r₀ : Stops (osc X₀ Y₀) k) (a : k≤i+j)
    (h₀ : Wave (osc X₀ Y₀) i n t F) :
    ∃ ℓ, Pattern (fun j => osc X₀ Y₀ j 0) i n t ℓ := by
  induction j generalizing i n t F with
  | zero =>
    refine ⟨fun j => i+j,by intros;dsimp only;omega,by intros;dsimp only;omega,?_⟩
    intro j l
    dsimp only
    apply Classical.byContradiction;intro h
    have := r₀ (i+j) (by omega) _ (h₀.1 j l) ((-1)^j*t) (by grind)
    have := h₀.2.2 j l
    grind
  | succ j ih =>
    cases n with
    | zero => exact ⟨fun _=>i,by intros;omega,by intros;omega,by intros;omega⟩
    | succ n =>
      by_cases b : 0≤t*osc X₀ Y₀ i 0
      · have u : Wave (osc X₀ Y₀) (i+1) n (-t) (fun j => F (j+1)) := by
          refine ⟨fun j h=>h₀.1 _ (by omega),fun j h=>h₀.2.1 (j+1) (by omega),?_⟩
          intro j h
          have := h₀.2.2 (j+1) (by omega)
          rw [Semiring.pow_succ,show i+(j+1)=i+1+j by omega] at this
          grind
        obtain ⟨ℓ,e,f,g⟩ := ih (by omega : k≤i+1+j) u
        refine ⟨fun j=>Nat.casesOn j i ℓ,?_,?_,?_⟩
        · intro a ha
          cases a with
          | zero => exact le_refl _
          | succ a => exact Nat.le_trans (Nat.le_succ _) (e a (by omega))
        · intro a ha
          cases a with
          | zero => exact e 0 (by omega)
          | succ a => exact f a (by omega)
        · intro a ha
          cases a with
          | zero => rw [Semiring.pow_zero,Semiring.one_mul];exact b
          | succ a =>
            have := g a (by omega)
            rw [Semiring.pow_succ]
            dsimp only
            grind
      obtain ⟨G,w⟩ := slide hc d h₀ (by grind)
      obtain ⟨ℓ,e,f,g⟩ := ih (by omega : k≤i+1+j) w
      exact ⟨ℓ,fun a h=>Nat.le_trans (Nat.le_succ _) (e a h),f,g⟩
#print axioms extract
end ArmAbs

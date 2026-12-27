import ArmAbsModel
import ArmAbsExtract
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ : Nat → R → R}
open Variation

structure Ground (U:Nat → R → R) (n:Nat) (t:R) (F:Nat → R) : Prop where
  range : ∀ i,i<n → 0≤F i ∧ F i≤t
  mono : ∀ i j,i≤j → j<n → F i≤F j
  vanish : ∀ i j,i≤j → j<n → F i=F j → U (j-i) (F i)=0

theorem appendZeros (r:Roots X₀ n t F) (v:∀ i,i<k → X₀ i 0=0) :
    ∃ u G, Ground X₀ (k+n) u G := by
  obtain ⟨u,p,q⟩ : ∃ u:R, 0≤u ∧ t≤u := by
    by_cases e:0≤t
    · exact ⟨t,e,le_refl _⟩
    exact ⟨0,by grind,by grind⟩
  refine ⟨u,fun i=>if i<k then 0 else F (i-k),?_,?_,?_⟩
  · intro i a
    dsimp only;split
    · exact ⟨le_refl _,p⟩
    obtain ⟨x,y⟩ := r.range (i-k) (by omega)
    exact ⟨le_of_lt x,le_trans y q⟩
  · intro i j l a
    dsimp only
    by_cases h:j<k
    · rw [if_pos h,if_pos (by omega)];exact le_refl _
    rw [if_neg h];split
    · exact le_of_lt (r.range _ (by omega)).1
    exact r.mono _ _ (by omega) (by omega)
  · intro i j l a
    dsimp only
    by_cases h:j<k
    · rw [if_pos h,if_pos (by omega)]
      exact fun _=>v _ (by omega)
    rw [if_neg h];split
    · intro e;have := (r.range (j-k) (by omega)).1;grind
    rw [show j-i=j-k-(i-k) by omega]
    exact r.vanish _ _ (by omega) (by omega)

theorem Ground.samples (hc:CompleteUnit R) (s:Smooth X₀ Y₀)
    (r:Ground (osc X₀ Y₀) (n+1) t F) :
    ∃ G,Wave (osc X₀ Y₀) 0 (n+1) 1 G := by
  classical
  let T := fun (j:Nat) (x:R) => if 1≤x then osc X₀ Y₀ j (x-1) else 1
  have one {x:R} {j:Nat} (a:T j x=0) : 1≤x ∧ osc X₀ Y₀ j (x-1)=0 := by
    unfold T at a;split at a <;> grind
  have v : Roots T (n+1) (t+1) (fun i=>F i+1) := by
    constructor
    · intro i j;have := r.range i j;grind
    · intro i j a b;have := r.mono i j a b;grind
    intro i j l h e
    have := (r.range i (by omega)).1
    dsimp only [T]
    rw [if_pos (by grind),show F i+1-1=F i by grind]
    exact r.vanish _ _ l h (by grind)
  have u : Rolle T (n+1) (t+1) := by
    intro i _ x y _ l _ h a
    obtain ⟨p,q⟩ := one h
    obtain ⟨_,w⟩ := one a
    obtain ⟨z,b,c,e⟩ := (s.rate i).rolle hc (show 0≤x-1 by grind)
      (show x-1<y-1 by grind) (q.trans w.symm)
    refine ⟨z+1,by grind,by grind,?_⟩
    rw [show T (i+1) (z+1)=osc X₀ Y₀ (i+1) z by unfold T;rw [if_pos (by grind),show z+1-1=z by grind]]
    change gain Y₀ i z*osc X₀ Y₀ (i+1) z=0 at e
    have := s.grow i (x:=z) (by grind)
    have := Field.inv_mul_cancel (show gain Y₀ i z≠0 by grind)
    have := congrArg (fun a => (gain Y₀ i z)⁻¹*a) e
    grind
  obtain ⟨G,b,_⟩ := nodes v u
  refine ⟨fun j=>G j-1,?_,?_,?_⟩
  · intro j l;have := (one (b.zero j l)).1;grind
  · intro j l;have := b.mono j (j+1) (by omega) (by omega);grind
  intro j l;rw [Nat.zero_add,(one (b.zero j l)).2];grind
end ArmAbs

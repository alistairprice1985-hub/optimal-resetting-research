import ContrastMoving
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

theorem tiny (hc:CompleteUnit R) : ∃ e:Nat → R,(∀ i,0<e i) ∧ Lim e 0 := by
  have hp (i:Nat) : 0<(i:R)+1 := by have := Moments.cast_nn (R:=R) i;grind
  refine ⟨fun i=>((i:R)+1)⁻¹,fun i=>inv_pos_iff.mpr (hp i),?_⟩
  intro d hd
  obtain ⟨n,h,_⟩ := DiskProof.stepCount hc hd zero_lt_one
  refine ⟨n,?_⟩
  intro i k
  have l : (n:R)≤(i:R) := by
    induction k with
    | refl => exact le_refl _
    | step k ih => rw [Semiring.natCast_succ];grind
  have := mul_le_mul_of_nonneg_right l (le_of_lt hd)
  unfold DiskProof.Close
  have := inv_pos_iff.mpr (hp i)
  constructor
  · grind
  apply (mul_lt_mul_iff_of_pos_left (hp i)).mp
  rw [Field.mul_inv_cancel (by have := hp i;grind)]
  grind

/-- Cofinal diagonal selection of n bounded nonnegative coordinates. -/
theorem select (hc:CompleteUnit R) (v:Nat → Nat → R) (n:Nat) (p:0<L)
    (q:∀j i,j<n → 0≤v j i ∧ v j i≤L) :
    ∃ σ,∃ a:Nat → R,Cofinal σ ∧ ∀j,j<n → Lim (fun i=>v j (σ i)) (a j) := by
  induction n with
  | zero=>exact ⟨fun i=>i,fun _=>0,fun i=>le_refl _,by intros;omega⟩
  | succ n ih=>
    obtain ⟨σ,a,d,w⟩ := ih (by intro j i h;apply q;omega)
    obtain ⟨e,t,s⟩ := tiny hc
    obtain ⟨b,u,c,k⟩ := compact hc t s (f:=fun i=>v n (σ i))
      (fun i=>(q _ _ (by omega)).1) p (Late.all (fun i=>(q _ _ (by omega)).2))
    refine ⟨_,fun i=>if i=n then b else a i,d.comp c,?_⟩
    intro j h
    by_cases m:j=n
    · subst j;simp only [if_true];exact k
    simp only [if_neg m];exact (w j (by omega)).pick c

theorem vanishLim (p:Across X₀ f) (l:Lim F x) (d:∀i,0≤F i) (z:∀i,X₀ i (F i)=0) :
    f x=0 := by
  have h := p (l.nn d) d l
  apply le_antisymm
  · exact h.le (Lim.const 0) (Late.all (fun i=>by rw [z i];exact le_refl _))
  exact (Lim.const 0).le h (Late.all (fun i=>by rw [z i];exact le_refl _))
end Contrast

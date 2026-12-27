import ContrastCarry
import JunctionLinkZero
import ArmAbsReport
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

open ArmAbs
variable {g₀:Arbor.Medium w₀ w₁ w₂ b c x y K}
theorem Ident.value (p:Ident m (g₀.meanTable hc 0)) (v:Result g₀ hc f) (l:0≤r) : m 0 r=f r := by
  obtain ⟨F,q,u⟩ := v.smooth
  rw [u r l]
  exact extendEq (p.1 0) q.diff
    (fun x l=>by rw [p.2 x l,←v.positive x l,u x (le_of_lt l)]) l

theorem Ident.native (p:Ident m (g₀.meanTable hc 0)) (i:Nat) (l:0<r) :
    m i r=Tower.signFac i*g₀.meanTable hc i r := by
  apply Tower.unique (F:=m) (G:=Tower.ordinary (g₀.meanTable hc))
    (fun j _=>Prism.der (p.1 j)) (Tower.valid ((g₀.solved hc).2 i)) _ i (le_refl _) r l
  intro x h
  rw [p.2 x h,Tower.ordinary,Tower.signFac,Semiring.one_mul]

theorem originCount (v:∀ i,i<n → 0≤F i) (d:∀ i j,i≤j → j<n → F i≤F j) :
    ∃ k,k≤n ∧ (∀i,i<k → F i=0) ∧ (∀i,k≤i → i<n → 0<F i) := by
  induction n with
  | zero=>exact ⟨0,by omega,by intros;omega,by intros;omega⟩
  | succ n ih=>
    by_cases u:0<F n
    · obtain ⟨k,w,q,p⟩ := ih (by intro i l;exact v i (by omega))
        (by intro i j a b;exact d i j a (by omega))
      refine ⟨k,by omega,q,?_⟩
      intro i a b
      by_cases h:i=n
      · exact h.symm ▸ u
      exact p i a (by omega)
    refine ⟨n+1,le_refl _,?_,by intros;omega⟩
    intro i l
    have := d i n (by omega) (by omega)
    have := v i l;grind

theorem unitReport (g:Clear.UniformMedium b c x y 1) (p:Ident m (g.meanTable hc 0)) :
    ArmAbs.Report m 2 := by
  intro n t F z
  obtain ⟨k,s,q,w⟩ := originCount (fun i h=>(z.range i h).1) z.mono
  have v := canonical hc g
  have l : Clear.Flat (physicalMean g hc) k := by
    refine ⟨m,fun r h=>(p.value v h).symm,?_⟩
    intro i a
    have := z.vanish 0 i (by omega) (by omega) (by rw [q 0 (by omega),q i a])
    rw [q 0 (by omega),Nat.sub_zero] at this
    exact ⟨p.1 i,this⟩
  have u : Roots (Stationary (g.meanTable hc)) (n-k) t (fun i=>F (k+i)) := by
    refine ⟨?_,?_,?_⟩
    · intro i a;exact ⟨w _ (by omega) (by omega),(z.range _ (by omega)).2⟩
    · intro i j a b;exact z.mono _ _ (by omega) (by omega)
    intro i j a b h
    have c := z.vanish (k+i) (k+j) (by omega) (by omega) h
    rw [show k+j-(k+i)=j-i by omega] at c
    unfold Stationary at *
    rw [p.native _ (w _ (by omega) (by omega))] at c
    have := signNZ (R:=R) (j-i+1)
    grind
  have := Clear.endpointBudget hc g v u l
  omega
end Contrast

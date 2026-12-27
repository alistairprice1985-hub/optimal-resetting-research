import TaperCount
import CountSmall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R} {E₀ : R → R}

/-- A dyadic description of the control parameter.
    For long arms k brackets the logarithm of min(K,L₁,L₂).
    For short arms u is the shorter length and k is zero. -/
structure Index (K L₁ L₂ u : R) (k : Nat) : Prop where
  pos : 0<u
  cap : u≤1
  l : u≤L₁
  r : u≤L₂
  modes : (k=0 ∧ (L₁=u ∨ L₂=u)) ∨
    (u=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤L₁ ∧ (2:R)^k≤L₂ ∧
     (K≤(2:R)^(k+1) ∨ L₁≤(2:R)^(k+1) ∨ L₂≤(2:R)^(k+1)))

def score (K u : R) (k : Nat) := 1+K*u^2*(1+(k:R))^2

theorem bracketBelow (hc : CompleteUnit R) (kp : 1≤K) :
    ∃ k : Nat,(2:R)^k≤K ∧ K≤(2:R)^(k+1) := by
  obtain ⟨k,i,j⟩:=_root_.Count.dyadicBracket hc kp
  cases k with
  | zero =>
    rw [Semiring.pow_zero] at i
    refine ⟨0,?_⟩
    rw [Semiring.pow_succ,Semiring.pow_zero]
    grind
  | succ k =>
    rw [Semiring.pow_succ] at j
    exact ⟨k,by grind,i⟩

theorem indexExists (hc : CompleteUnit R) (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) :
    ∃ u k, Index K L₁ L₂ u k := by
  obtain ⟨x,j,s,t⟩ : ∃ x,x≤L₁ ∧ x≤L₂ ∧ (L₁=x ∨ L₂=x) := by
    by_cases p : L₁≤L₂
    · exact ⟨L₁,le_refl _,p,Or.inl rfl⟩
    exact ⟨L₂,by grind,le_refl _,Or.inr rfl⟩
  by_cases a : x≤1
  · exact ⟨x,0,by grind,a,j,s,Or.inl ⟨rfl,t⟩⟩
  have b : 1≤x := by grind
  have m:=le_trans b j
  have v:=le_trans b s
  by_cases h : x≤K
  · obtain ⟨k,p,q⟩:=bracketBelow hc b
    exact ⟨1,k,zero_lt_one,le_refl _,m,v,Or.inr ⟨rfl,le_trans p h,le_trans p j,le_trans p s,by grind⟩⟩
  obtain ⟨k,p,q⟩:=bracketBelow hc kp
  exact ⟨1,k,zero_lt_one,le_refl _,m,v,Or.inr ⟨rfl,p,by grind,by grind,Or.inl q⟩⟩

theorem allow
    (h : K≤(2:R)^(k+1) ∨ L₁≤(2:R)^(k+1) ∨ L₂≤(2:R)^(k+1)) :
    Allowed L₁ K (k+1) ∨ Allowed L₂ K (k+1) := by
  have t:=(GrowthPower.below (R:=R) (k+1))
  have v:=cast_nn (R:=R) (k+1)
  have y:=sq_nonneg (a:=(2:R)^(k+1)-1)
  unfold Allowed
  grind

#print axioms indexExists

end Optical.Taper

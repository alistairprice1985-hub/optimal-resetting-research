import SemigroupSurvival

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem baseSlope (hc : CompleteUnit R) (l : 0<L) (p : Pr L F f) (k : Pr L f g)
    (z : F 0=0) (n : Nonneg L F) : 0≤f 0 := by
  by_cases a : 0≤f 0
  · exact a
  obtain ⟨B,b₁,m⟩ := k.ok.bound
  obtain ⟨δ,i,j⟩ := splitTol (show 0< -f 0 by grind) (show 0<2*B by grind)
  obtain ⟨x,o,t,u⟩ := smaller l i
  have v := mul_le_mul_of_nonneg_left (le_of_lt u) (le_of_lt b₁)
  have h := p.increment hc (le_refl 0) (le_of_lt o) (le_of_lt t)
    (x:=f 0-B*δ) (y:=f 0+B*δ) (by
      intro y a b
      have := k.lip hc m (le_refl _) a (le_trans b (le_of_lt t))
      have := mul_le_mul_of_nonneg_left b (le_of_lt b₁)
      grind)
  have := n x ⟨le_of_lt o,le_of_lt t⟩
  have := mul_pos o (show 0< -(f 0+B*δ) by grind)
  grind

def Drift (L D:R) (f:R → R) :=
  ∀ x y, 0≤x → x≤y → y≤L → f y-f x≤L*D

theorem drift (hc : CompleteUnit R) (p : Poisson L s ρ (refuel s r z f) F g)
    (m : within L K ρ) (i : 0<s) (j : 0≤r) (o : 0≤z)
    (v : ∀ x,Inside L x → f x≤1 ∧ F x≤f x) : Drift L (K*r) g := by
  intro x y a b c
  obtain ⟨B,l,w⟩ := p.slope.ok.bound
  have k₀ := m 0 ⟨le_refl _,p.length⟩
  have := mul_le_mul_of_nonneg_right (show y-x≤L by grind)
    (mul_nonneg (show 0≤K by grind) j)
  suffices q : g y-g x≤(y-x)*(K*r) by exact le_trans q this
  apply And.right (a:=(y-x)*(-B)≤g y-g x)
  apply p.slope.increment hc a b c
  intro t u h
  have g₀ : Inside L t := ⟨le_trans a u,le_trans h c⟩
  refine ⟨(w _ g₀).1,?_⟩
  have d := v t g₀
  have h₁ : s*F t-refuel s r z f t≤r := by
    have := mul_le_mul_of_nonneg_left d.2 (le_of_lt i)
    have := mul_le_mul_of_nonneg_left d.1 j
    have := mul_nonneg j o
    unfold refuel;grind
  have := mul_le_mul_of_nonneg_left h₁ (show 0≤ρ t by have := p.floor _ g₀;grind)
  have := mul_le_mul_of_nonneg_right (m _ g₀).2 j
  grind

theorem driftControl (i : 0≤c ∧ 0≤b ∧ 0≤d ∧ 0≤e)
    (k : 0≤K) (a : 0≤B) (u : H.trunk 0≤B)
    (p : Drift c K H.trunk) (q : Drift b K H.bridge) (v : Drift d K H.back)
    (w : Drift e K H.side) (j : Joined c b U H) (y : H.back d=0 ∧ H.side e=0) :
    Size c b d e (B+(c+b+d+e)*K) H := by
  obtain ⟨i₁,i₂,i₃,i₄⟩ := i
  have p₀ := p 0 c (le_refl _) i₁ (le_refl _)
  have q₀ := q 0 b (le_refl _) i₂ (le_refl _)
  have v₀ := v 0 d (le_refl _) i₃ (le_refl _)
  have w₀ := w 0 e (le_refl _) i₄ (le_refl _)
  have := j.forkFlux
  have := j.jointFlux
  have := mul_nonneg i₁ k
  have := mul_nonneg i₂ k
  have := mul_nonneg i₃ k
  have := mul_nonneg i₄ k
  constructor
  · intro x l;have := p 0 x (le_refl _) l.1 l.2;have := p x c l.1 l.2 (le_refl _);grind
  · intro x l;have := q 0 x (le_refl _) l.1 l.2;have := q x b l.1 l.2 (le_refl _);grind
  · intro x l;have := v 0 x (le_refl _) l.1 l.2;have := v x d l.1 l.2 (le_refl _);grind
  · intro x l;have := w 0 x (le_refl _) l.1 l.2;have := w x e l.1 l.2 (le_refl _);grind

end Stopped

import SemigroupApprox
import SemigroupCompose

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

structure C₀ (c b d e:R) (U:Arbor.Tree R) : Prop where
  tr : EdgeC c U.trunk
  br : EdgeC b U.bridge
  ba : EdgeC d U.back
  si : EdgeC e U.side
  tip : U.trunk 0=0
  fork : U.trunk c=U.bridge 0 ∧ U.trunk c=U.side 0
  joint : U.bridge b=U.back 0

theorem C₀.strong (s₀ : C₀ c b d e U) (hc : CompleteUnit R)
    (l : 0≤c ∧ 0≤b ∧ 0≤d ∧ 0≤e) : Strong c b d e U := by
  obtain ⟨i,j,k,m⟩ := l
  intro ε h₁
  obtain ⟨F,f,f',a,g,x,y,o,p,h⟩ := s₀.tr.approximate hc i h₁
  obtain ⟨G,g₁,g',a₁,h₂,x₁,y₁,o₁,p₁,h₃⟩ := s₀.br.approximate hc j h₁
  obtain ⟨J,j₁,j',a₂,h₄,x₂,y₂,o₂,p₂,h₅⟩ := s₀.ba.approximate hc k h₁
  obtain ⟨K,k₁,k',a₃,h₆,x₃,y₃,o₃,p₃,h₇⟩ := s₀.si.approximate hc m h₁
  refine ⟨⟨F,G,J,K⟩,⟨f,g₁,j₁,k₁⟩,⟨f',g',j',k'⟩,
    ⟨⟨a,g⟩,⟨a₁,h₂⟩,⟨a₂,h₄⟩,⟨a₃,h₆⟩,?_,x.trans s₀.tip,p₂,p₃⟩,?_⟩
  · have := s₀.joint
    have := s₀.fork
    constructor <;>dsimp only <;>grind (ematch:=0)
  apply Close.flip
  intro q
  cases q with
  | trunk t l => exact h t l
  | bridge t l => exact h₃ t l
  | back t l => exact h₅ t l
  | side t l => exact h₇ t l

theorem prCont (hc : CompleteUnit R) (a : Pr L F f) : EdgeC L F := by
  obtain ⟨K,k,u⟩ := a.ok.bound
  intro x hx ε m
  obtain ⟨δ,j,w⟩ := splitTol m k
  refine ⟨δ,j,?_⟩
  intro y hy p q
  rcases (show x≤y ∨ y≤x from le_total) with i|i
  · have := a.lip hc u hx.1 i hy.2
    have := mul_le_mul_of_nonneg_left q (le_of_lt k)
    grind
  have := a.lip hc u hy.1 i hx.2
  have := mul_le_mul_of_nonneg_left p (le_of_lt k)
  grind

theorem edgeClosure (hc : CompleteUnit R)
    (p : ∀ ε:R, 0<ε → ∃ F g, Pr L F g ∧ within L ε (pair (-1) f F)) :
    EdgeC L f := by
  intro x hx ε l
  obtain ⟨δ,k,e⟩ := splitTol l (show (0:R)<3 by grind)
  obtain ⟨F,g,i,j⟩ := p δ k
  obtain ⟨d,m,t⟩ := prCont hc i x hx δ k
  refine ⟨d,m,?_⟩
  intro y hy a b
  have u := j x hx
  have v := j y hy
  have := t y hy a b
  unfold pair at u v
  grind

theorem scalarEq (a : ∀ ε:R, 0<ε → -ε≤x-y ∧ x-y≤ε) : x=y := by
  by_cases p : x<y
  · have := a ((y-x)/2) (by grind)
    grind
  by_cases p₁ : y<x
  · have := a ((x-y)/2) (by grind)
    grind
  grind

theorem Strong.c₀ (a : Strong c b d e U) (hc : CompleteUnit R)
    (l : 0≤c ∧ 0≤b ∧ 0≤d ∧ 0≤e) : C₀ c b d e U := by
  obtain ⟨i,j,k,m⟩ := l
  refine ⟨edgeClosure hc ?_,edgeClosure hc ?_,edgeClosure hc ?_,edgeClosure hc ?_,?_,?_,?_⟩
  · intro ε p;obtain ⟨_,_,_,w,q⟩ := a ε p; exact ⟨_,_,w.tr.pos,q.size.t⟩
  · intro ε p;obtain ⟨_,_,_,w,q⟩ := a ε p; exact ⟨_,_,w.br.pos,q.size.j⟩
  · intro ε p;obtain ⟨_,_,_,w,q⟩ := a ε p; exact ⟨_,_,w.ba.pos,q.size.k⟩
  · intro ε p;obtain ⟨_,_,_,w,q⟩ := a ε p; exact ⟨_,_,w.si.pos,q.size.a⟩
  · apply scalarEq
    intro ε p
    obtain ⟨_,_,_,w,q⟩ := a ε p
    have c₀ := q (.trunk 0 ⟨le_refl _,i⟩)
    dsimp only [Spot.get] at c₀
    rw [w.end0] at c₀
    exact c₀
  · constructor <;> apply scalarEq <;> intro ε p <;>
      obtain ⟨δ,t,g⟩ := splitTol p (show (0:R)<2 by grind) <;>
      obtain ⟨_,_,_,w,q⟩ := a δ t <;>
      have u := q.size.t c ⟨i,le_refl _⟩ <;>
      have v := q.size.j 0 ⟨le_refl _,j⟩ <;>
      have o := q.size.a 0 ⟨le_refl _,m⟩ <;>
      have := w.join.fork <;> dsimp only [mix,pair] at u v o <;> grind (ematch:=0)
  apply scalarEq
  intro ε p
  obtain ⟨δ,t,g⟩ := splitTol p (show (0:R)<2 by grind)
  obtain ⟨_,_,_,w,q⟩ := a δ t
  have u := q.size.j b ⟨j,le_refl _⟩
  have v := q.size.k 0 ⟨le_refl _,k⟩
  have := w.join.joint
  dsimp only [mix,pair] at u v
  grind

end Stopped

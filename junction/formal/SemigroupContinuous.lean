import SemigroupCross
import SpreadApprox
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {L x y z t a b e h d A K : R} {n : Nat} {f g F U V : R → R}


/-- Pointwise continuity relative to the closed physical edge. -/
def EdgeC (L : R) (f : R → R) :=
  ∀ x,Inside L x → ∀ e:R,0<e → ∃ d:R,0<d ∧ ∀ y,Inside L y → x-d≤y → y≤x+d →
    -e≤f y-f x ∧ f y-f x≤e

namespace EdgeC

private theorem around (p : EdgeC L f) (he : 0<e) (hx : Inside L x) :
    ∃ d, 0<d ∧ ∀ y z, Inside L y → Inside L z → x-d≤y → y≤x+d → y-d≤z → z≤y+d →
      -e≤f z-f y ∧ f z-f y≤e := by
  obtain ⟨u,hu,m⟩ := splitTol he (show (0:R)<2 by grind)
  obtain ⟨v,hv,l⟩ := p x hx u hu
  obtain ⟨d,hd,w⟩ := splitTol hv (show (0:R)<2 by grind)
  refine ⟨d,hd,?_⟩
  intro y z hy hz i j k l'
  have := l y hy (by grind) (by grind)
  have := l z hz (by grind) (by grind)
  grind

theorem uniform (hc : CompleteUnit R) (hl : 0≤L) (p : EdgeC L f) (he : 0<e) :
    ∃ d, 0<d ∧ ∀ x y, Inside L x → Inside L y → x-d≤y → y≤x+d →
      -e≤f y-f x ∧ f y-f x≤e := by
  let S : R → Prop := fun t => Inside L t ∧ ∃ d, 0<d ∧
    ∀ x y, Inside t x → Inside L y → x-d≤y → y≤x+d → -e≤f y-f x ∧ f y-f x≤e
  obtain ⟨d,hd,h⟩ := around p he ⟨le_refl 0,hl⟩
  have i : S 0 := by
    refine ⟨⟨le_refl _,hl⟩,d,hd,?_⟩
    intro x y hx hy l u
    obtain ⟨a,b⟩ := hx
    exact h x y ⟨a,le_trans b hl⟩ hy (by grind) (by grind) l u
  obtain ⟨r,j,l⟩ := High.boundedLub hc S i (show 0 < L+1 by grind)
    (fun x s => ⟨s.1.1,by have := s.1.2; grind⟩)
  have a := j _ i
  have b := l L (fun _ s => s.1.2)
  obtain ⟨δ,k,q⟩ := around p he ⟨a,b⟩
  have near : ∃ x, S x ∧ r-δ ≤ x := by
    apply Classical.byContradiction; intro bad
    have := l (r-δ) (fun x hx => by
      by_cases c : r-δ ≤ x
      · exact False.elim (bad ⟨x,hx,c⟩)
      grind)
    grind
  obtain ⟨t,u,w⟩ := near
  obtain ⟨v,hv,m⟩ := u.2
  obtain ⟨s,hs,s₁,s₂⟩ := smaller hv k
  have ext : ∀ z, Inside L z → z≤r+δ → S z := by
    intro z hz hzr
    refine ⟨hz,s,hs,?_⟩
    intro x y hx hy i₁ i₂
    obtain ⟨hx₁,hx₂⟩ := hx
    by_cases ht : x≤t
    · exact m x y ⟨hx₁,ht⟩ hy (by grind) (by grind)
    exact q x y ⟨hx₁,le_trans hx₂ hz.2⟩ hy (by grind) (by grind) (by grind) (by grind)
  by_cases c : L≤r+δ
  · exact (ext L ⟨hl,le_refl _⟩ c).2
  have := j _ (ext (r+δ) ⟨by grind,by grind⟩ (le_refl _))
  grind


theorem bounded (hc : CompleteUnit R) (hl : 0≤L) (p : EdgeC L f) :
    ∃ a b,∀ x,Inside L x → a≤f x ∧ f x≤b := by
  obtain ⟨d,v,w⟩ := uniform hc hl p (zero_lt_one (R:=R))
  have interval (i:Nat) (x:R) (hx:Inside L x) (u:x≤(i:R)*d) :
      f 0-(i:R)≤f x ∧ f x≤f 0+(i:R) := by
    induction i generalizing x with
    | zero =>
      rw [show x=0 by have := hx.1;grind]
      grind
    | succ i ih =>
      rw [Semiring.natCast_succ] at u ⊢
      by_cases q : x≤(i:R)*d
      · have := ih x hx q;grind
      have y : Inside L ((i:R)*d) := ⟨timeNN v i,by have := hx.2;grind⟩
      have := ih _ y (le_refl _)
      have := w _ _ y hx (by grind) (by grind)
      grind
  let n := tick d L+1
  obtain ⟨_,o⟩ := tickAt hc v hl
  exact ⟨_,_,fun x hx => interval n x hx (by unfold n;rw [Semiring.natCast_succ];have := hx.2;grind)⟩

theorem envelope (hc : CompleteUnit R) (hl : 0≤L) (p : EdgeC L f) (he : 0<e) :
    ∃ A, 0<A ∧ ∀ x y, Inside L x → Inside L y →
      -(e+A*(y-x)^2)≤f y-f x ∧ f y-f x≤e+A*(y-x)^2 := by
  obtain ⟨d,hd,m⟩ := uniform hc hl p he
  obtain ⟨a,b,q⟩ := bounded hc hl p
  have := q 0 ⟨le_refl _,hl⟩
  obtain ⟨A,hA,eq⟩ := splitTol (show 0<1+b-a by grind) (mul_pos hd hd)
  refine ⟨A,hA,?_⟩
  intro x y hx hy
  have := q x hx
  have := q y hy
  by_cases l : x-d≤y ∧ y≤x+d
  · have := m x y hx hy l.1 l.2
    have := mul_nonneg (le_of_lt hA) (sq_nonneg (a:=y-x))
    grind
  have r : d*d≤(y-x)^2 := by
    by_cases j : x-d≤y
    · have := mul_nonneg (show 0≤y-x-d by grind) (show 0≤y-x+d by grind)
      grind
    have := mul_nonneg (show 0≤x-y-d by grind) (show 0≤x-y+d by grind)
    grind
  have := mul_le_mul_of_nonneg_left r (le_of_lt hA)
  grind


end EdgeC
end Stopped

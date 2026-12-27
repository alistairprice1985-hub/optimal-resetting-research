import OpticExponential
import OpticArc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
variable {q : R} {σ l ρ E : R → R}
theorem Anchor.identity {l : R} (p : Anchor a q l b) : 4*a*b=(1+l)^2 := by
  have u : (1+l)*(1+q)=2 := by have := p.slope;grind
  have h := congrArg (fun x => x^2) u
  dsimp only at h
  have := p.scale
  apply cancelRight (square (show 0<1+q by have := p.small;grind))
  grind

theorem backwards {D f : R → R} (hc : CompleteUnit R) (m : Pr L D f) (h : 0≤L)
    (i : ∀ x,0<x → x<L → 0≤D x*f x) (q : D L=0) : D 0=0 := by
  have u := riseOpen hc (m.product m hc) (le_refl _) h (le_refl _) (by
    intro x j k
    have := i x j k
    unfold flux;grind)
  rw [q] at u
  by_cases e : D 0<0
  · have := square (show 0< -D 0 by grind);grind
  by_cases e : 0<D 0
  · have := square e;grind
  grind

theorem Profile.conserve (p : Profile L σ l ρ) (hc : CompleteUnit R)
    {F : R → R} (g : Pr L F (fun t => F t*(2*σ t-0)))
    (j : a*ρ L=F L*((1+l L)*(1+l L))) :
    a*ρ 0=F 0*((1+l 0)*(1+l 0)) := by
  obtain ⟨d,_,a0,_,i⟩ := p.slope
  have u := (Pr.const (L:=L) hc 1).plus a0 hc
  have y := (p.deriv.scale hc a).minus (g.product (u.product u hc) hc) hc
  have v := backwards hc y p.len (by
    intro x m n
    have e : d x=σ x*(l x^2-1) := (i x m n).1.symm
    have r := p.inv _ m n
    have b := p.pos _ m n
    have k : 2*σ x*l x*(a*ρ x)=a*(2*l x) := by
      rw [show 2*σ x*l x*(a*ρ x)=a*(2*l x)*(σ x*ρ x) by grind,r,Semiring.mul_one]
    have z := mul_nonneg (mul_nonneg b.1 b.2) (sq_nonneg (a:=a*ρ x-F x*((1+l x)*(1+l x))))
    unfold flux;dsimp only [realRe];rw [e]
    change 0≤(a*ρ x-F x*((1+l x)*(1+l x)))*(a*(2*l x)-_)
    rw [←k];grind) (by change a*ρ L-F L*((1+l L)*(1+l L))=0;grind)
  change a*ρ 0-F 0*((1+l 0)*(1+l 0))=0 at v
  grind
#print axioms Profile.conserve
end Optical

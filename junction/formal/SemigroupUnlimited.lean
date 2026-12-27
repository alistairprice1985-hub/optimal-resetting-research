import SemigroupOccupation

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

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

/-- The supremum of finite lower sums. Used with nonnegative observables. -/
def Lifetime (f:R → R) (x:R) :=
  (∀ t y, Lower f t y → y≤x) ∧ ∀ v,(∀ t y, Lower f t y → y≤v) → x≤v

/-- Limit of integrals over expanding finite intervals, allowing signed observables. -/
def Improper (f:R → R) (x:R) :=
  ∀ ε:R,0<ε → ∃ a:R,0<a ∧ ∀ t:R,a≤t → ∃ y,Integral f t y ∧ x-ε≤y ∧ y≤x+ε

theorem Lifetime.unique (p:Lifetime f x) (q:Lifetime f y) : x=y :=
  le_antisymm (p.2 _ q.1) (q.2 _ p.1)

theorem Improper.unique (p:Improper f x) (q:Improper f y) : x=y := by
  apply scalarEq
  intro ε z
  obtain ⟨δ,d₀,j⟩:=splitTol z (show (0:R)<2 by grind)
  obtain ⟨a,l,g⟩:=p δ d₀
  obtain ⟨b,u,v⟩:=q δ d₀
  obtain ⟨c,h,k,n⟩:=g (a+b) (by grind)
  obtain ⟨d,w,f₀,w₁⟩:=v (a+b) (by grind)
  have := h.2 _ w.1
  have := w.2 _ h.1
  grind

theorem Improper.lifetime (p:Improper f x) (g:∀ t,0≤t → 0≤f t) :
    Lifetime f x := by
  constructor
  · intro t y h
    by_cases j : x<y
    · obtain ⟨δ,z,u⟩:=splitTol (show 0<y-x by grind) (show (0:R)<2 by grind)
      obtain ⟨a,v,w⟩:=p δ z
      obtain ⟨q,i,l,m⟩:=w (a+t) (by have := h.nn;grind)
      have := i.1 _ (Lower.step h (show t≤a+t by grind) (fun t' x _=>g _ (le_trans h.nn x)))
      grind
    grind
  intro v bd
  by_cases j : v<x
  · obtain ⟨δ,z,u⟩:=splitTol (show 0<x-v by grind) (show (0:R)<2 by grind)
    obtain ⟨a,m,w⟩:=p δ z
    obtain ⟨q,i,l,x₀⟩:=w a (le_refl _)
    have :=i.2 _ (bd _)
    grind
  grind

namespace Killed
variable (p:Killed c b d e r W S₁) (hc:CompleteUnit R) (nw:Network c b d e W)
variable (rr:0≤r) (cp:0<c) (q:Potential c b d e r W U (unit R))
include p hc nw rr cp q
theorem improperAt (f:Potential c b d e r W H V) (v:CGraph c b d e V) (o:Spot c b d e) :
    Improper (point S₁ o V) (o.get H) := by
  intro ε i
  obtain ⟨a,j,g⟩:=p.vanishes hc nw rr cp q ((f.negative hc).strong.reg hc) i
  refine ⟨a,j,?_⟩
  intro t l
  have :=g t l o
  exact ⟨_,p.occupationAt hc nw rr cp f v o (le_trans (le_of_lt j) l),by grind,by grind⟩

theorem lifetimeAt (f:Potential c b d e r W H V) (v:CGraph c b d e V)
    (w:Each c b d e V) (o:Spot c b d e) :
    Lifetime (point S₁ o V) (o.get H) :=
  (p.improperAt hc nw rr cp q f v o).lifetime (fun _ _=>p.positiveAt (v.reg hc nw) w _ _)

theorem potentialPositive (f:Potential c b d e r W H V) (v:CGraph c b d e V)
    (w:Each c b d e V) : Each c b d e H :=
  posOf (fun o=>(p.lifetimeAt hc nw rr cp q f v w o).1 0 0 .start)

theorem uniquePotential (f:Potential c b d e r W H V) (g:Potential c b d e r W J V)
    (v:CGraph c b d e V) : Same c b d e H J :=
  fun o=>(p.improperAt hc nw rr cp q f v o).unique (p.improperAt hc nw rr cp q g v o)

theorem inverse (v:CGraph c b d e V) : ∃ H, Potential c b d e r W H V ∧
    C₀ c b d e H ∧ (∀ J,Potential c b d e r W J V → Same c b d e H J) ∧
    (∀ o:Spot c b d e,∀ x,Improper (point S₁ o V) x ↔ x=o.get H) ∧
    (Each c b d e V → ∀ o:Spot c b d e,∀ x,Lifetime (point S₁ o V) x ↔ x=o.get H) := by
  obtain ⟨H,f⟩:=q.solve hc nw rr (v.reg hc nw)
  refine ⟨H,f,f.continuous hc nw,fun _ g=>p.uniquePotential hc nw rr cp q f g v,?_,?_⟩
  · intro o x
    have g:=p.improperAt hc nw rr cp q f v o
    exact ⟨fun i=>i.unique g,fun y=>by rw [y];exact g⟩
  intro w o x
  have g:=p.lifetimeAt hc nw rr cp q f v w o
  exact ⟨fun i=>i.unique g,fun y=>by rw [y];exact g⟩
end Killed
#print axioms Killed.inverse

end Stopped


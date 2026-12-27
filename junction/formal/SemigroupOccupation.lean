import SemigroupPotential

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

namespace Killed
variable (p:Killed c b d e r W S₁)
include p
theorem positiveAt (q:RegTree c b d e U) (g:Each c b d e U)
    (o:Spot c b d e) (t:R) : 0≤point S₁ o U t := by
  unfold point
  split
  next z => exact posAt (p.positive _ (le_of_lt z) U q g) o
  next => exact posAt g o

theorem dominated (q:RegTree c b d e U) (g:Size c b d e B U) (o:Spot c b d e) (t:R) :
    -(B*point S₁ o (unit R) t)≤point S₁ o U t ∧
    point S₁ o U t≤B*point S₁ o (unit R) t := by
  unfold point
  split
  next z =>
    have u:=unitReg c b d e
    have a:=le_of_lt z
    have i:=posAt (p.positive _ a _ (regMix B q u)
      ⟨plusUnit g.t,plusUnit g.j,plusUnit g.k,plusUnit g.a⟩) o
    have j:=posAt (p.positive _ a _ (regMix B (regMix (-2) q q) u)
      ⟨minusUnit g.t,minusUnit g.j,minusUnit g.k,minusUnit g.a⟩) o
    rw [p.linear t a _ _ q u B o,o.mixAt] at i
    rw [p.linear t a _ _ (regMix (-2) q q) u B o,o.mixAt,
      p.linear t a _ _ q q (-2) o,o.mixAt] at j
    grind
  next => rw [o.oneGet,Semiring.mul_one];exact g.atSpot o

theorem flipPoint (q:RegTree c b d e U) (o:Spot c b d e) (t:R) :
    point S₁ o (opposite U) t= -point S₁ o U t := by
  unfold point
  split
  next z =>
    rw [opposite,p.linear t (le_of_lt z) _ _ q q _ o,o.mixAt];grind
  next => exact o.oppositeAt _

variable (hc:CompleteUnit R) (nw:Network c b d e W) (rr:0≤r) (cp:0<c)
include hc nw rr cp
theorem occupationAt (q:Potential c b d e r W U V) (v:CGraph c b d e V)
    (o:Spot c b d e) (i:0≤t) :
    Integral (point S₁ o V) t (o.get U-point S₁ o U t) := by
  have j:=p.dynkinAt hc nw rr cp o q v i
  rw [p.flipPoint ((q.negative hc).strong.reg hc) o t,o.oppositeAt,
    show -point S₁ o U t- -o.get U=o.get U-point S₁ o U t by grind] at j
  exact j

theorem initialBound (q:Potential c b d e r W U (unit R)) (bd:Size c b d e B U)
    (o:Spot c b d e) (i:0≤t) : t*point S₁ o (unit R) t≤2*B := by
  have w:=p.live hc nw rr cp o
  have j:=(p.occupationAt hc nw rr cp q (unitGraph hc _ _ _ _) o i).1 _
    (Lower.step .start i (fun z a b => w.dec z t a b))
  have a:=bd.atSpot o
  have l:=p.dominated ((q.negative hc).strong.reg hc) bd o t
  have :=mul_le_mul_of_nonneg_left (w.range t i).2 (show 0≤B by grind)
  grind (ematch:=0)

theorem arbitrarySmall (q:Potential c b d e r W U (unit R)) (i:0<ε) :
    ∃ a:R,0<a ∧ ∀ t:R,a≤t → ∀ o:Spot c b d e,point S₁ o (unit R) t≤ε := by
  obtain ⟨B,w,bd⟩:=boundedTree ((q.negative hc).strong.reg hc)
  obtain ⟨a,j,k⟩:=splitTol (show 0<2*B by grind) i
  refine ⟨a,j,?_⟩
  intro t v o
  have m:=le_trans (le_of_lt j) v
  have l:=p.initialBound hc nw rr cp q bd o m
  have y:=mul_le_mul_of_nonneg_left v (le_of_lt i)
  apply (mul_le_mul_iff_of_pos_left (lt_of_lt_of_le j v)).mp
  grind (ematch:=0)

theorem vanishes (q:Potential c b d e r W U (unit R))
    (v:RegTree c b d e V) (i:0<ε) :
    ∃ a:R,0<a ∧ ∀ t:R,a≤t → ∀ o:Spot c b d e,-ε≤point S₁ o V t ∧ point S₁ o V t≤ε := by
  obtain ⟨B,z,k⟩:=boundedTree v
  obtain ⟨δ,m,l⟩:=splitTol i z
  obtain ⟨a,j,g⟩:=p.arbitrarySmall hc nw rr cp q m
  refine ⟨a,j,?_⟩
  intro t y o
  have :=mul_le_mul_of_nonneg_left (g t y o) (le_of_lt z)
  have :=p.dominated v k o t
  grind (ematch:=0)
end Killed
#print axioms Killed.occupationAt
#print axioms Killed.vanishes

end Stopped


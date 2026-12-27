import FineCeiling
import JunctionEndpoint

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Prism.JunctionLink Arbor
variable {d e q b c S:ℝ} {w v z:ℝ→ℝ} {f:ℝ→ℝ}


theorem missingArm (g:Medium w v z b c d e K)
    (cut:d=0 ∨ e=0) (a:Achieves q (physicalMean g complete) n) : n≤1:=by
  obtain ⟨F,⟨⟨y,_,_,un⟩,_⟩,s⟩:=Prism.JunctionLink.absent complete g cut
  have h (x:ℝ) (l:0≤x): Short.val F x=physicalMean g complete x:=
    ((RealRestart.canonical g).spatial x l _).mp (s x l)
  obtain ⟨M,t,m,p⟩:=a
  have e (i:ℕ) (l:i<n) : t i=y:=by
    obtain ⟨v,u⟩:=p.contacts i l
    apply (un _).mp
    refine ⟨v,1,zero_lt_one,?_⟩
    intro z j _ _
    rw [h _ v,h _ j,u]
    exact m z j
  by_contra o
  have b:=p.ordered (show 0<1 by omega) (show 1<n by omega)
  rw [e 0 (by omega),e 1 (by omega)] at b
  exact (lt_irrefl _) b

theorem largeCount (g:Medium w v z b c d e K) (dl:d≤L₁) (el:e≤L₂)
    (qt:2≤q) (budget:stock K L₁ L₂≤q^k)
    (u:Achieves q (physicalMean g complete) n):n≤k+24:=by
  obtain ⟨_,_,_,dp,ep⟩:=g.lengths
  rcases dp.eq_or_lt with a|a
  · have := missingArm g (Or.inl a.symm) u;omega
  rcases ep.eq_or_lt with b|b
  · have := missingArm g (Or.inr b.symm) u;omega
  have sm:=min_le_min (le_refl (1:ℝ)) (min_le_min dl el)
  have h:=pow_le_pow_left₀ (le_min zero_le_one (le_min dp ep)) sm 2
  have kn:=g.bound
  have t:stock K d e≤q^k := le_trans
    (mul_le_mul_of_nonneg_left h (show 0≤K by linarith)) budget
  obtain ⟨_,_,_,o⟩:=u
  exact (RealRestart.relative a b kn qt t).1 g (RealRestart.canonical g) o

#print axioms missingArm
#print axioms largeCount
end Spacing

end RealRestart

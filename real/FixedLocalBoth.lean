import FixedPositionLaw
import FixedLocalOrder
import FixedLocalUnique
import FixedLocalScale

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}

/-- The quantitative separation at one and the same geometry and budget.
The first assertion is uniform over the entire class, the second is a
smooth realization. The origin remains the sole absolute minimizer. -/
theorem fixedSeparation (bp:0<b) (cp:0<c) (unit:b+c=1) (N:ℕ) :
    ∃ K X:ℝ,1≤K ∧ 0<X ∧ X≤1 ∧ K*X^3=1 ∧
      (∀n:ℕ,PossibleFixed b c K X X n → b*c*(n:ℝ)^4≤10^87*(b*c+1)) ∧
      ∃ m:ℕ,N<m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧ UniqueList b c K X m:=by
  obtain ⟨K,X,k,xp,x1,i,t,a,w⟩:=chooseScale (mul_pos bp cp) (bcCap bp cp unit) N
  obtain ⟨m,_,p,h⟩:=uniqueWells k bp cp unit xp x1 t a
  refine ⟨K,X,k,xp,x1,i,?_,m,?_,p,h⟩
  · intro n q
    obtain ⟨d,e,f,l,_,_,_,g,o⟩:=q
    obtain ⟨_,_,_,dp,ep⟩:=g.lengths
    have u:=jointMono dp ep f l
    rw [show joint X X=X^3 by unfold joint;rw [max_self];ring] at u
    have y:=mul_le_mul_of_nonneg_left u (show 0≤K by linarith)
    linarith [fixedJoint g o]
  by_contra! e
  have v:=pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr e : (m:ℝ)≤N) 4
  linarith

#print axioms fixedSeparation
#print axioms positionLaw
#print axioms localOrder

end Junction
end RealRestart

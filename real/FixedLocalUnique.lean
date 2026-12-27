import FixedLocalOnly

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

/-- Smooth arms of equal length. Zero is uniquely optimal.
All listed stationary points are strictly suboptimal local minima of equal height. -/
def UniqueList (b c K X:ℝ) (m:ℕ):=
  ∃ w v,UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ g:Medium flat w v b c X X K,
      FirstVisitMeans g (physicalMean g complete) ∧
      (∀r:ℝ,0<r → physicalMean g complete 0 < physicalMean g complete r) ∧
      ∃ qs:List ℝ, qs.length=m ∧ qs.Nodup ∧ ∃ a:ℝ,
        physicalMean g complete 0<a ∧
        ∀r∈qs,StrictAt (physicalMean g complete) r ∧ physicalMean g complete r=a

theorem toUnique (o:ZeroDesign b c K X m) (one:1≤m) : UniqueList b c K X m:=by
  obtain ⟨x,y,Z,B,px,xy,zp,_,_,_,_,_,h⟩:=o
  obtain ⟨qs,j,s,t⟩:=chooseDistinct xy m
  obtain ⟨w,v,p,q,g,u,f⟩:=h qs j t smoothForm
  have z (r:ℝ) (l:r∈qs) : StrictAt (physicalMean g complete) r ∧ physicalMean g complete r=B/Z:=by
    obtain ⟨i,e⟩:=strictFloor zp px l (t r l).1 (t r l).2 f
    exact ⟨i,(eq_div_iff zp.ne').mpr (by rwa [mul_comm])⟩
  refine ⟨w,v,nearVertex p,nearVertex q,g,realization g,u,qs,j,s,B/Z,?_,z⟩
  have hm:qs[0]'(by omega) ∈ qs:=List.getElem_mem _
  exact (u _ (z _ hm).1.1).trans_eq (z _ hm).2

/-- An explicit short-length regime with a unique global minimizer and
many other equal-depth local minima. The lower and upper fourth-power
budgets have matching growth in K and X at a fixed junction. -/
theorem uniqueWells (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (xp:0<X) (x1:X≤1) (low:10^96*X<(b*c)^4)
    (big:10^210<K*(b*c)^2*X^2) :
    ∃ m:ℕ,1≤m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧ UniqueList b c K X m:=by
  obtain ⟨m,i,j,o⟩:=zeroDesign kp bp cp unit xp x1 low big
  exact ⟨m,i,j,toUnique o i⟩

#print axioms uniqueWells

end Junction
end RealRestart

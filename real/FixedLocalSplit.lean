import FixedLocalScale
import FixedLocalWells
import FixedOffer
import FixedUpper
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


/-- A single strictly better rate beats the entire list of local optima. -/
def Inferior (b c K L₁ L₂:ℝ) (m:ℕ) :=
  ∃w v,UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃g:Medium flat w v b c L₁ L₂ K,
      FirstVisitMeans g (physicalMean g complete) ∧
      ∃ qs:List ℝ, qs.length=m ∧ qs.Nodup ∧ ∃ a s:ℝ, 0<s ∧ s*(K*min L₁ L₂)=1 ∧
        physicalMean g complete s<a ∧
        ∀r∈qs,StrictAt (physicalMean g complete) r ∧ physicalMean g complete r=a ∧
          ¬IsMinOn (physicalMean g complete) (Ici 0) r

theorem inferior {P:Prop} (h:Wells b c K L₁ L₂ m P) (j:P) : Inferior b c K L₁ L₂ m:=by
  obtain ⟨w,v,p,q,g,f,l,z,nd,A,t,i⟩:=h
  obtain ⟨s,sp,ss,win⟩:=i j
  refine ⟨_,_,p,q,g,f,l,z,nd,A,s,sp,ss,win,?_⟩
  intro r h
  obtain ⟨u,v⟩:=t r h
  refine ⟨u,v,?_⟩
  intro e
  have k:=(globalIff.mpr ⟨u.1.le,e⟩).2 s sp.le
  exact not_le.mpr win (v.symm.le.trans k)

/-- At fixed junction the maximal global count can remain bounded
while the number of distinct equal-height strictly suboptimal local
minima grows without bound, even on smooth, equal-length arms. -/
theorem separation (bp:0<b) (cp:0<c) (unit:b+c=1) (N:ℕ) :
    ∃ K X:ℝ,1≤K ∧ 0<X ∧ X≤1 ∧ K*X^3=1 ∧
      (∀n:ℕ,PossibleFixed b c K X X n → b*c*(n:ℝ)^4≤10^87*(b*c+1)) ∧
      ∃ m:ℕ,N<m ∧ Inferior b c K X X m:=by
  obtain ⟨K,X,k,xp,x1,i,t,a,w⟩:=chooseScale (mul_pos bp cp) (bcCap bp cp unit) N
  obtain ⟨m,_,p,h⟩:=shortWells k bp cp unit xp xp (by simpa only [min_self] using x1) (by simpa only [min_self] using a)
  rw [min_self] at p h
  refine ⟨K,X,k,xp,x1,i,?_,m,?_,inferior h t⟩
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

#print axioms separation

end Junction
end RealRestart

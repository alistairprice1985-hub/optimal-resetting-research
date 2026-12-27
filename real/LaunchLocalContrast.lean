import LaunchLocal

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
open Junction Optical.Taper

variable {b c K X : ℝ} {m : ℕ}
set_option maxHeartbeats 1600000

def RegularLosing (b c K X : ℝ) (m : ℕ) :=
  ∃ w v, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ (g:Medium flat w v b c X X K), ∃π Y, Runs g π Y ∧
      (∀r:ℝ,0<r → reported g π Y 0 < reported g π Y r) ∧
      ∃qs:List ℝ,qs.length=m ∧ qs.Nodup ∧ ∃a:ℝ,
        reported g π Y 0<a ∧
        ∀r∈qs,StrictAt (reported g π Y) r ∧ reported g π Y r=a ∧
          HasDerivAt (reported g π Y) 0 r ∧ 0<deriv (deriv (reported g π Y)) r

/-- The lower bound applies at every admissible pair K,X. -/
theorem regularWells (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (xp:0<X) (x1:X≤1) (low:10^96*X<(b*c)^4)
    (big:10^210<K*(b*c)^2*X^2) :
    ∃m:ℕ,1≤m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧ RegularLosing b c K X m:=by
  obtain ⟨m,i,j,x,y,Z,B,t,_,xy,zp,_,_,_,h⟩:=localPrescription kp bp cp unit xp x1 low big
  obtain ⟨qs,len,nd,pts⟩:=chooseDistinct xy m
  obtain ⟨w,v,l,k,g,π,Y,o,zero,floor,reg,_⟩:=h qs len nd pts
  have eq (r:ℝ) (p:r∈qs) : reported g π Y r=B/Z:=by
    have q:=((floor r (pts r p).1 (pts r p).2).2.mpr p).symm
    exact (eq_div_iff zp.ne').mpr (by rwa [mul_comm])
  have hm:qs[0]'(by omega) ∈ qs:=List.getElem_mem _
  refine ⟨m,i,j,w,v,l,k,g,π,Y,o,zero,qs,len,nd,B/Z,?_,?_⟩
  · exact (zero _ (reg _ hm).1.1).trans_eq (eq _ hm)
  intro r p
  exact ⟨(reg r p).1,eq r p,(reg r p).2⟩

/-- Global counts stay bounded even over the capped class. Equal-level
positive local minima in a single smooth medium have positive curvature. -/
theorem regularSeparation (bp:0<b) (cp:0<c) (unit:b+c=1) (N:ℕ):
    ∃ K X:ℝ,1≤K ∧ 0<X ∧ X≤1 ∧ K*X^3=1 ∧
      (∀n:ℕ,At K b c (fun d e=>d≤X ∧ e≤X) GlobalRates n →
        b*c*(n:ℝ)^4≤10^87*(b*c+1)) ∧
      ∃ m:ℕ,N<m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧ RegularLosing b c K X m:=by
  obtain ⟨K,X,k,xp,x1,i,t,a,w⟩:=chooseScale (mul_pos bp cp) (bcCap bp cp unit) N
  obtain ⟨m,_,p,h⟩:=regularWells k bp cp unit xp x1 t a
  refine ⟨K,X,k,xp,x1,i,?_,m,?_,p,h⟩
  · intro n q
    obtain ⟨d,e,f,l,_,_,_,g,o⟩:=atUpper (L₁:=X) (L₂:=X) (fun _ _ p=>p) n q
    obtain ⟨_,_,_,dp,ep⟩:=g.lengths
    have u:=jointMono dp ep f l
    rw [show joint X X=X^3 by unfold joint;rw [max_self];ring] at u
    have y:=mul_le_mul_of_nonneg_left u (show 0≤K by linarith)
    linarith [fixedJoint g o]
  by_contra! e
  have v:=pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr e : (m:ℝ)≤N) 4
  linarith

#print axioms regularWells
#print axioms regularSeparation

end RealRestart.Launch


import LaunchExact

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Optical.Taper

/-- All rates are evaluated using first visits of trials in the same
realization. The mean at the prescribed rates is independent of
their locations in the interval. -/
def Built (K L₁ L₂ b B t x y:ℝ) (s:List ℝ) :=
  ∃w v:ℝ→ℝ,UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃(g:Medium flat w v b (1-b) L₁ L₂ K), ∃π Y, Runs g π Y ∧
      RegularOptima (reported g π Y) s ∧
      (∀r:ℝ, 0≤r → B≤b*reported g π Y r ∧ (B=b*reported g π Y r ↔ r∈s)) ∧
      Depth.Control b B t x y s (reported g π Y)

theorem design (kp:1≤K) (l:0<L₁) (u:0<L₂) (big:10^41≤Phi K L₁ L₂):
    ∃ k:ℕ, 1≤k ∧ Phi K L₁ L₂≤10^23*(k:ℝ) ∧
    ∀ m:ℕ,1≤m → m≤k →
    ∃x y B t:ℝ,0<x ∧ x<y ∧ 0<B ∧ 0<t ∧
      2*t≤((2*m:ℕ):ℝ)*(y-x) ∧ 10^44*t*((2*m:ℕ):ℝ)^2=1 ∧
    ∀s:List ℝ,s.length=m → s.Nodup → (∀r∈s,x<r ∧ r<y) →
      Built K L₁ L₂ (min 1 (min L₁ L₂)/2) B t x y s:=by
  obtain ⟨k,i,j,h⟩:=attachedRange kp l u big
  refine ⟨k,i,j,?_⟩
  intro m p c
  obtain ⟨x,y,B,t,px,xy,b,g,v,z,a,_⟩:=h m p c
  refine ⟨x,y,B,t,px,xy,b,g,v,z,?_⟩
  intro s i j r
  obtain ⟨w,v,l₁,l₂,g,n,c,d⟩:=a.1 s i j r
  obtain ⟨π,Y,o⟩:=existsRuns g
  refine ⟨w,v,l₁,l₂,g,π,Y,o,regular o.eq.symm n,?_,?_⟩
  · intro r t
    rw [o.eq t]
    exact c r t
  intro r i j
  rw [o.eq (px.trans i).le]
  exact d r i j

def Losing (b c K X:ℝ) (m:ℕ):=
  ∃ w v,UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ (g:Medium flat w v b c X X K), ∃π Y, Runs g π Y ∧
      (∀r:ℝ,0<r → reported g π Y 0 < reported g π Y r) ∧
      ∃ qs:List ℝ, qs.length=m ∧ qs.Nodup ∧ ∃ a:ℝ,
        reported g π Y 0<a ∧
        ∀r∈qs,StrictAt (reported g π Y) r ∧ reported g π Y r=a

theorem losing {X:ℝ} (h:UniqueList b c K X n) : Losing b c K X n:=by
  obtain ⟨w,v,i,j,g,_,c,s,l,t,a,p,q⟩:=h
  obtain ⟨π,Y,o⟩:=existsRuns g
  refine ⟨w,v,i,j,g,π,Y,o,?_,s,l,t,a,(o.eq (mem_Ici.mpr (le_refl (0:ℝ)))).trans_lt p,?_⟩
  · intro r t
    rw [o.eq (mem_Ici.mpr (le_refl (0:ℝ))),o.eq t.le]
    exact c _ t
  intro r t
  obtain ⟨i,j⟩:=q r t
  exact ⟨strictPoint o.eq.symm i,(o.eq i.1.le).trans j⟩

/-- For arbitrarily many strict suboptimal minima at one height there
are smooth experiments with zero uniquely optimal. Even allowing all
profiles and all shorter lengths, the global count remains bounded. -/
theorem separation (bp:0<b) (cp:0<c) (unit:b+c=1) (N:ℕ):
    ∃ K X:ℝ,1≤K ∧ 0<X ∧ X≤1 ∧ K*X^3=1 ∧
      (∀n:ℕ,At K b c (fun d e=>d≤X ∧ e≤X) GlobalRates n →
        b*c*(n:ℝ)^4≤10^87*(b*c+1)) ∧
      ∃ m:ℕ,N<m ∧ K*(b*c)^2*X^2≤10^138*(m:ℝ)^4 ∧ Losing b c K X m:=by
  obtain ⟨K,X,k,x,u,v,h,m,i,z,q⟩:=fixedSeparation bp cp unit N
  refine ⟨K,X,k,x,u,v,?_,m,i,z,losing q⟩
  intro n t
  exact h n (atUpper (fun _ _ p=>p) n t)

#print axioms design
#print axioms losing
#print axioms separation
end RealRestart.Launch

import LaunchLaw

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Optical.Taper Filter Topology
variable {s : List ℝ} {m B Z X : ℝ}

theorem minimum (a:EqOn f h (Ici 0)) (r:ℝ) :
    (0≤r ∧ IsMinOn f (Ici 0) r) ↔ (0≤r ∧ IsMinOn h (Ici 0) r):=by
  simp only [isMinOn_iff]
  constructor <;> rintro ⟨p,i⟩ <;> refine ⟨p,?_⟩ <;> intro t j
  · rw [←a p,←a j]
    exact i t j
  · rw [a p,a j]
    exact i t j

theorem regular (a:EqOn f h (Ici 0)) (v:RegularOptima f s):RegularOptima h s:=by
  refine ⟨fun r=>(minimum a r).symm.trans (v.1 r),?_⟩
  intro r i
  obtain ⟨p,d,z⟩:=v.2 r i
  have e:f =ᶠ[𝓝 r] h:=eventuallyEq_of_mem (Ici_mem_nhds p) a
  exact ⟨p,d.congr_of_eventuallyEq e.symm,z.trans_eq e.deriv.deriv_eq⟩

theorem strictPoint (a:EqOn f h (Ici 0)) (p:StrictAt f r):StrictAt h r:=by
  obtain ⟨i,j,d,z⟩:=p
  have e:f =ᶠ[𝓝 r] h:=eventuallyEq_of_mem (Ici_mem_nhds i) a
  refine ⟨i,?_,e.deriv_eq.symm.trans d,?_⟩
  · filter_upwards [show ∀ᶠ t in 𝓝 r,f r≤f t from j,e] with t u w
    exact (a i.le).symm.trans_le (u.trans_eq w)
  filter_upwards [z,e] with t u w
  intro l
  exact (a i.le).symm.trans_lt ((u l).trans_eq w)

def ExactCost (K L₁ L₂ b c Z B:ℝ) (s:List ℝ) :=
  ∃w v:ℝ→ℝ, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ (g:Medium flat w v b c L₁ L₂ K), ∃π Y, Runs g π Y ∧
    ∀r:ℝ,0≤r → B≤Z*reported g π Y r ∧ (B=Z*reported g π Y r ↔ r∈s)

/-- A single open interval, common level and geometry. Every nonempty
finite subset up to the proved size can be the exact optimizer set
of a smooth experiment at those same lengths. -/
theorem fixedPrescription (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (u:0<L₂)
    (big:10^54<(b*c)^3*psi K L₁ L₂) :
    ∃ k:ℕ, 1≤k ∧ (b*c)^3*psi K L₁ L₂≤10^54*(k:ℝ) ∧
    ∃ x y Z B:ℝ, 0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 2≤10^44*((2*k:ℕ):ℝ)^3*(y-x) ∧
    ∀ qs : List ℝ,1≤qs.length → qs.length≤k → (∀ r∈qs,x<r ∧ r<y) →
      ExactCost K L₁ L₂ b c Z B qs:=by
  obtain ⟨k,p,g,x,y,Z,B,i,j,z,t,f,h⟩:=fixedMenus kp bp cp unit l u big
  refine ⟨k,p,g,x,y,Z,B,i,j,z,t,f,?_⟩
  intro qs v a hq
  obtain ⟨w,v,i,j,g,_,q⟩:=h qs v a hq smoothForm
  obtain ⟨π,Y,o⟩:=existsRuns g
  refine ⟨w,v,nearVertex i,nearVertex j,g,π,Y,o,?_⟩
  intro r t
  rw [o.eq t]
  exact q _ t

#print axioms minimum
#print axioms regular
#print axioms strictPoint
#print axioms fixedPrescription
end RealRestart.Launch

import PhysicalAttachments
import SearchProcesses

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor Set Short.RI Short.Vol

/-- Restrict to the specified lengths and to arms which are smooth and
    identically one close to their attachments, with a unit-density path. -/
def Collared (K L₁ L₂ : ℝ) (n:ℕ) :=
  let b:=min 1 (min L₁ L₂)/2
  ∃w v:ℝ→ℝ, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃g:Medium flat w v b (1-b) L₁ L₂ K,
      FirstVisitMeans g (physicalMean g complete) ∧ GlobalRates (physicalMean g complete) n

theorem collaredOne (kp:1≤K) (l:0<L₁) (r:0<L₂) : Collared K L₁ L₂ 1:=by
  let b:=min 1 (min L₁ L₂)/2
  have bp:0<b:=half_pos (lt_min zero_lt_one (lt_min l r))
  have bl:b≤1/2:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  let g : Medium flat flat flat b (1-b) L₁ L₂ K :=
    ⟨⟨uniform ℝ,⟨regularC 1,fun _ _=>le_rfl⟩,regularC 1,fun _ _=>le_rfl⟩,
      ⟨fun _ _=>kp,fun _ _=>kp,fun _ _=>kp⟩,bp.le,by linarith,by ring,l.le,r.le⟩
  have p : UnitNearVertex flat:=⟨contDiff_const,1,zero_lt_one,fun _ _=>rfl⟩
  obtain ⟨x,h⟩:=(Prism.JunctionLink.canonical complete g).attained
  refine ⟨flat,flat,p,p,g,realization g,[x],rfl,by simp,?_⟩
  intro y hy
  rw [show y=x by simpa using hy]
  exact globalIff.mp h

theorem collaredMaximum (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    ∃n,Largest (Collared K L₁ L₂) n ∧
      Phi K L₁ L₂≤10^41*(n:ℝ) ∧ (n:ℝ)≤10^21*Phi K L₁ L₂:=by
  have ub (n:ℕ) (t:Collared K L₁ L₂ n) : (n:ℝ)≤10^21*Phi K L₁ L₂:=by
    obtain ⟨w,v,_,_,g,_,q⟩:=t
    exact countAt g le_rfl le_rfl (.inl (localOfGlobal q))
  have h:=collaredOne kp l r
  obtain ⟨n,a,p⟩:=peak ⟨1,h⟩ ub
  refine ⟨n,a,?_,p⟩
  by_cases j:10^41≤Phi K L₁ L₂
  · obtain ⟨M,u,v,z⟩:=attachedRange kp l r j
    obtain ⟨x,y,B,t,_,_,_,_,_,_,⟨_,w,f,i,q,g,s,len,d,e,_⟩,_⟩:=z M u le_rfl
    have m:Collared K L₁ L₂ M :=
      ⟨w,f,i,q,g,realization g,s,len,d,fun _ h=>(e.1 _).mpr h⟩
    have c : (M:ℝ)≤(n:ℝ):=Nat.cast_le.mpr (a.2 _ m)
    have : (0:ℝ)≤(M:ℝ):=by positivity
    linarith
  have c : (1:ℝ)≤(n:ℝ):=by exact_mod_cast a.2 _ h
  linarith

#print axioms collaredMaximum
end RealRestart

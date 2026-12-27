import PhysicalCount

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor Set

def RegularOptima (f:ℝ→ℝ) (s:List ℝ) :=
  (∀x,(0≤x ∧ IsMinOn f (Ici 0) x) ↔ x∈s) ∧
  ∀x∈s,0<x ∧ HasDerivAt f 0 x ∧ 0<deriv (deriv f) x

def Prescribe (K L₁ L₂ b : ℝ) (m:ℕ) :=
  ∃x y B t:ℝ,0<x ∧ x<y ∧ 0<B ∧ 0<t ∧
    2*t≤((2*m:ℕ):ℝ)*(y-x) ∧ 10^44*t*((2*m:ℕ):ℝ)^2=1 ∧
  ∀s:List ℝ,s.length=m → s.Nodup → (∀r∈s,x<r ∧ r<y) →
  ∃p q : Polynomial ℝ,∃g:Medium flat (fun x=>p.eval x) (fun x=>q.eval x) b (1-b) L₁ L₂ K,
    RegularOptima (physicalMean g complete) s ∧
    (∀r∈s,B=b*physicalMean g complete r) ∧
    Depth.Control b B t x y s (physicalMean g complete)

def Separate (K L₁ L₂ b : ℝ) (m:ℕ) :=
  ∃p q : Polynomial ℝ,∃g:Medium flat (fun x=>p.eval x) (fun x=>q.eval x) b (1-b) L₁ L₂ K,
    ∃s:List ℝ,s.length=m ∧ s.Nodup ∧ RegularOptima (physicalMean g complete) s ∧
      ∀δ:ℝ,Depth.Visible (2*m) δ → Robust.Selected m (1+δ) (physicalMean g complete)

theorem realizeRange {m:ℕ} {b:ℝ} (t:Depth.Available complete b (1-b) K L₁ L₂ m) :
    Prescribe K L₁ L₂ b m ∧ Separate K L₁ L₂ b m:=by
  constructor
  · obtain ⟨x,y,B,t,px,xy,pB,pt,i,j,A⟩:=t.2
    refine ⟨x,y,B,t,px,xy,pB,pt,i,j,?_⟩
    intro s l h a
    obtain ⟨w,v,p,q,g,r,d,z,k⟩:=A s l h a
    obtain ⟨P,rfl⟩:=asPolynomial p
    obtain ⟨Q,rfl⟩:=asPolynomial q
    exact ⟨P,Q,g,⟨fun x=>globalIff.symm.trans (r x),fun x u=>regularMinimum k u⟩,
      fun x u=>(d x ((r x).mpr u).1).2.mpr u,z⟩
  obtain ⟨w,v,p,q,g,s,l,d,e,u,z⟩:=t.1
  obtain ⟨P,rfl⟩:=asPolynomial p
  obtain ⟨Q,rfl⟩:=asPolynomial q
  exact ⟨P,Q,g,s,l,d,⟨fun x=>globalIff.symm.trans (e x),fun _ h=>regularMinimum u h⟩,z⟩

theorem junctionOfIndex (s:Index K L₁ L₂ u k) : u=min 1 (min L₁ L₂):=by
  apply le_antisymm (le_min s.cap (le_min s.l s.r))
  rcases s.modes with ⟨_,r|r⟩|⟨r,_⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans r.le)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans r.le)
  exact (min_le_left _ _).trans r.ge

theorem prescriptionRange (kp:1≤K) (l:0<L₁) (r:0<L₂) (big:10^41≤Phi K L₁ L₂) :
    ∃M:ℕ,1≤M ∧ Phi K L₁ L₂≤10^23*(M:ℝ) ∧
      ∀m:ℕ,1≤m → m≤M →
      Prescribe K L₁ L₂ (min 1 (min L₁ L₂)/2) m ∧ Separate K L₁ L₂ (min 1 (min L₁ L₂)/2) m:=by
  obtain ⟨u,k,i,_,_⟩:=polynomialOrder kp l r
  have a:=(scorePhi kp i).2.2
  have b:=pow_le_pow_left₀ (by positivity) big 4
  obtain ⟨M,v,z,h⟩:=Depth.allCounts complete kp i (by linarith)
  refine ⟨M,v,?_,?_⟩
  · apply unquartic (by positivity)
    rw [mul_pow]
    linarith [show (0:ℝ)≤(M:ℝ)^4 by positivity]
  rw [←junctionOfIndex i]
  exact fun m h₁ h₂=>realizeRange (h m h₁ h₂)
#print axioms prescriptionRange
end RealRestart

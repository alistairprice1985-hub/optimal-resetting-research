import PhysicalCut
import BoundaryOrder
import BoundaryGrid

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor Set Boundary
variable {m : ℕ} {b B:ℝ}

def Realization (P : (ℝ→ℝ)→Prop) (K L₁ L₂ b B t x y : ℝ) (m : ℕ) :=
  (∀s:List ℝ,s.length=m → s.Nodup → (∀r∈s,x<r ∧ r<y) →
    ∃w v:ℝ→ℝ,P w ∧ P v ∧ ∃g:Medium flat w v b (1-b) L₁ L₂ K,
      RegularOptima (physicalMean g complete) s ∧
      (∀r:ℝ, 0≤r → B≤b*physicalMean g complete r ∧ (B=b*physicalMean g complete r ↔ r∈s)) ∧
      Depth.Control b B t x y s (physicalMean g complete)) ∧
  (∃w v:ℝ→ℝ,P w ∧ P v ∧ ∃g:Medium flat w v b (1-b) L₁ L₂ K,
      ∃s:List ℝ,s.length=m ∧ s.Nodup ∧ RegularOptima (physicalMean g complete) s ∧
      ∀δ:ℝ,Depth.Visible (2*m) δ → Robust.Selected m (1+δ) (physicalMean g complete))

theorem deliver {P:(ℝ→ℝ)→Prop} (mode : Design ℝ) (s : ∀ w,mode.accepts w → P w)
    (bp:0<b) (pB:0<B) (pt:0<t) (px:0<x) (pos:1≤m)
    (time:10^44*t*((2*m:ℕ):ℝ)^2=1) (area:2*t≤((2*m:ℕ):ℝ)*(y-x))
    (a : ∀qs:List ℝ,qs.length=m → (∀r∈qs,x<r ∧ r<y) →
      ExactDeep mode complete b (1-b) L₁ L₂ K B t x y qs) :
    Realization P K L₁ L₂ b B t x y m:=by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  constructor
  · intro qs l nd r
    obtain ⟨w,v,p,q,g,u,h,d,j⟩:=Boundary.convert complete bp pB pt px (a qs l r) nd r
    exact ⟨w,v,s w p,s v q,g,⟨fun x=>globalIff.symm.trans (u x),fun x z=>regularMinimum j z⟩,h,d⟩
  obtain ⟨w,v,p,q,g,qs,l,nd,u,j,d⟩:=Boundary.grid complete bp pB pt px rfl pos time area a
  exact ⟨w,v,s w p,s v q,g,qs,l,nd,⟨fun x=>globalIff.symm.trans (u x),fun x z=>regularMinimum j z⟩,d⟩

def MatchedRange (K L₁ L₂ b : ℝ) (m:ℕ) :=
  ∃x y B t:ℝ,0<x ∧ x<y ∧ 0<B ∧ 0<t ∧
    2*t≤((2*m:ℕ):ℝ)*(y-x) ∧ 10^44*t*((2*m:ℕ):ℝ)^2=1 ∧
    Realization UnitNearVertex K L₁ L₂ b B t x y m ∧
    ∀N:ℕ,Realization (JetNearVertex N) K L₁ L₂ b B t x y m

/-- The same rate interval and mean work for smooth profiles equal to one
    near the attachments and for polynomials with any finite matching order. -/
theorem matchedRange (bp:0<b) (pos:1≤m) (a:Available complete b (1-b) K L₁ L₂ m) :
    MatchedRange K L₁ L₂ b m:=by
  obtain ⟨x,y,B,t,px,xy,pB,pt,i,j,A⟩:=a
  refine ⟨x,y,B,t,px,xy,pB,pt,i,j,?_,?_⟩
  · exact deliver smoothForm (fun _=>nearVertex) bp pB pt px pos j i
      (fun s l h=>A s l h smoothForm)
  intro N
  exact deliver (jets ℝ (N+1)) (fun _ z=>(jetAtVertex z).1) bp pB pt px pos j i
    (fun s l h=>A s l h (jets ℝ (N+1)))
#print axioms matchedRange
end RealRestart

import FixedFactory
import PhysicalSmooth
import SwitchReal

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed

/-- The medium is smooth on both full-length arms, and has unit density
on the path and on both sides of the junction. -/
def SmoothFixed (b c K L₁ L₂:ℝ) (m:ℕ) :=
  ∃w v:ℝ→ℝ,UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃g:Medium flat w v b c L₁ L₂ K,
      FirstVisitMeans g (physicalMean g complete) ∧ GlobalRates (physicalMean g complete) m

def PossibleFixed (b c K L₁ L₂:ℝ) (n:ℕ) :=
  ∃d e:ℝ,d≤L₁ ∧ e≤L₂ ∧ ∃ (w v z:ℝ→ℝ) (g:Medium w v z b c d e K),
    GlobalRates (physicalMean g complete) n

theorem fixedOne (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    SmoothFixed b c K L₁ L₂ 1:=by
  let g : Medium flat flat flat b c L₁ L₂ K :=
    ⟨⟨uniform ℝ,⟨regularC 1,fun _ _=>le_rfl⟩,regularC 1,fun _ _=>le_rfl⟩,
      ⟨fun _ _=>kp,fun _ _=>kp,fun _ _=>kp⟩,bp.le,cp,unit,l.le,r.le⟩
  have p : UnitNearVertex flat:=⟨contDiff_const,1,zero_lt_one,fun _ _=>rfl⟩
  obtain ⟨x,h⟩:=(Prism.JunctionLink.canonical complete g).attained
  refine ⟨flat,flat,p,p,g,realization g,[x],rfl,by simp,?_⟩
  intro y hy
  rw [show y=x by simpa using hy]
  exact globalIff.mp h

/-- List interpolation with one common mean for every list on the same
interval and every prescribed endpoint design. -/
def RangeAt (b c K L₁ L₂:ℝ) (m:ℕ) :=
  ∃ x y Z B, 0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
    ∀ qs : List ℝ,qs.length=m → (∀ r∈qs,x<r ∧ r<y) →
      ∀ mode : Boundary.Design ℝ, Fixed.Exact mode complete b c L₁ L₂ K Z B qs

theorem rangeSmooth (p:RangeAt b c K L₁ L₂ m) : SmoothFixed b c K L₁ L₂ m:=by
  obtain ⟨x,y,_,_,_,xy,_,_,_,h⟩:=p
  obtain ⟨qs,l,nd,v⟩:=chooseDistinct xy m
  obtain ⟨w,u,p,q,g,eq,_⟩:=h qs l v smoothForm
  refine ⟨w,u,nearVertex p,nearVertex q,g,realization g,qs,l,nd,?_⟩
  exact fun r t=>globalIff.mp ((eq r).mpr t)

#print axioms fixedOne
#print axioms rangeSmooth

end Junction
end RealRestart

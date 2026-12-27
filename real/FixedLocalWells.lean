import FixedLocalOffer
import FixedLocalStrict
import FixedLocalRival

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

/-- There are m distinct strict local minima with identical mean.
When 'lose' is true a single explicit comparison rate beats all m. -/
def Wells (b c K L₁ L₂:ℝ) (m:ℕ) (lose:Prop) :=
  ∃w v,UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃g:Medium flat w v b c L₁ L₂ K,
      FirstVisitMeans g (physicalMean g complete) ∧
      ∃ qs:List ℝ, qs.length=m ∧ qs.Nodup ∧ ∃ a:ℝ,
        (∀r∈qs,StrictAt (physicalMean g complete) r ∧ physicalMean g complete r=a) ∧
        (lose → ∃s:ℝ,0<s ∧ s*(K*min L₁ L₂)=1 ∧ physicalMean g complete s<a)

theorem realizeShort (kp:1≤K) (x1:min L₁ L₂≤1)
    (cost:1≤K*min L₁ L₂) (o:LocalDesign b c K L₁ L₂ (min L₁ L₂) m) :
    Wells b c K L₁ L₂ m (10^96*min L₁ L₂<(b*c)^4):=by
  obtain ⟨x,y,Z,B,px,xy,zp,zm,p,lb,_,_,build⟩:=o
  obtain ⟨qs,l,nd,i⟩:=chooseDistinct xy m
  obtain ⟨w,v,u,t,g,f⟩:=build qs l i smoothForm
  refine ⟨w,v,nearVertex u,nearVertex t,g,realization g,qs,l,nd,B/Z,?_,?_⟩
  · intro r h
    obtain ⟨a,b⟩:=strictFloor zp px h (i r h).1 (i r h).2 f
    exact ⟨a,(eq_div_iff zp.ne').mpr (by rwa [mul_comm])⟩
  intro tiny
  have h:L₁≤min L₁ L₂ ∨ L₂≤min L₁ L₂:=by
    rcases le_total L₁ L₂ with i|i
    · exact Or.inl (le_min le_rfl i)
    exact Or.inr (le_min i le_rfl)
  obtain ⟨s,j,k,v⟩:=Prism.JunctionLink.rival complete g h x1 cost
  exact ⟨s,j,k,beat kp tiny lb zp zm p (mul_div_cancel₀ _ zp.ne') v⟩

theorem shortWells (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (x1:min L₁ L₂≤1)
    (big:10^210<K*(b*c)^2*(min L₁ L₂)^2) :
    ∃ m:ℕ,1≤m ∧ K*(b*c)^2*(min L₁ L₂)^2≤10^138*(m:ℝ)^4 ∧
      Wells b c K L₁ L₂ m (10^96*min L₁ L₂<(b*c)^4):=by
  obtain ⟨m,i,j,u⟩:=shortLocal kp bp cp unit (lt_min l r) x1 (min_le_left _ _) (min_le_right _ _) big
  exact ⟨m,i,j,realizeShort kp x1 (enoughMass kp bp cp unit (lt_min l r) x1 big) u⟩

#print axioms shortWells

end Junction
end RealRestart

import PositionLarge
import PhysicalCut
import SearchProcesses
import PositionCapReal

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

open Short.RI
/-- Full-length smooth witnesses with unit path and unit near the vertex.
All separating inequalities are strict. No restriction on further optima. -/
def Smooth (K b c L₁ L₂ q : ℝ) (k:ℕ) : Prop :=
  ∃ w v : ℝ→ℝ, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ g:Medium flat w v b c L₁ L₂ K,
      FirstVisitMeans g (physicalMean g complete) ∧
      Robust.Selected k q (physicalMean g complete)

/-- The greater class allows every density covered by the diffusion theorem,
both shorter arms, and equality at a separating point. -/
def Allowed (K b c L₁ L₂ q : ℝ) (k:ℕ) : Prop :=
  ∃d e:ℝ,d≤L₁ ∧ e≤L₂ ∧ ∃ (w v z:ℝ→ℝ) (g:Medium w v z b c d e K),
    Achieves q (physicalMean g complete) k

theorem Smooth.includes (p:Smooth K b c L₁ L₂ q k) (i:1≤k) :
    Allowed K b c L₁ L₂ q k:=by
  obtain ⟨w,v,_,_,g,_,h⟩:=p
  exact ⟨_,_,le_rfl,le_rfl,_,_,_,g,achieves h i⟩

theorem Smooth.reduce (p:Smooth K b c L₁ L₂ q k) (lt:t≤q) :
    Smooth K b c L₁ L₂ t k:=by
  obtain ⟨w,v,x,y,g,r,h⟩:=p
  exact ⟨w,v,x,y,g,r,relax (RealRestart.canonical g) h lt⟩

theorem witness {f:ℝ→ℝ} (x:UnitNearVertex w) (y:UnitNearVertex v)
    (p:Position.Physical complete b c L₁ L₂ K w v f) (s:Robust.Selected k q f):
    Smooth K b c L₁ L₂ q k:=by
  obtain ⟨g,u⟩:=p
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have h:=Prism.JunctionLink.canonical complete g
  have j:=Fine.carry s (fun r a=>(h.spatial _ a _).mp ((u.spatial _ a _).mpr rfl))
  exact ⟨_,_,x,y,g,realization g,j⟩

theorem one (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (q:ℝ) : Smooth K b c L₁ L₂ q 1:=by
  have x:UnitNearVertex flat:=⟨contDiff_const,1,zero_lt_one,fun _ _ => rfl⟩
  obtain ⟨_,u,s⟩:=Robust.single complete bp.le cp unit l.le r.le kp q
  exact witness x x u s

theorem realizePlan (p:Position.Plan b c L₁ L₂ K T a₁ a₂ B₁ B₂ A)
    (q₂:2≤q) (pos:1≤k) (cost:(4096000*q)^(2*k)≤T) :
    Smooth K b c L₁ L₂ q k:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨w,v,_,x,y,u,s⟩:=p.large smoothForm complete q₂ pos cost
  exact witness (nearVertex x) (nearVertex y) u s.selected

#print axioms one
#print axioms realizePlan

end RealRestart.Spacing.PositionBase

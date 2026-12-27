import FixedLocalWells
import FixedPsi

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

/-- One witness for both counts. -/
def StrictFixed (b c K L₁ L₂:ℝ) (n:ℕ):=Wells b c K L₁ L₂ n False

theorem emptyLocal (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    StrictFixed b c K L₁ L₂ 0:=by
  obtain ⟨w,u,p,q,g,h,_⟩:=fixedOne kp bp cp unit l r
  exact ⟨w,u,p,q,g,h,[],rfl,by simp,0,by simp,False.elim⟩

theorem strictGlobal (p:RangeAt b c K L₁ L₂ m) :
    StrictFixed b c K L₁ L₂ m:=by
  obtain ⟨x,y,Z,B,xp,xy,zp,_,_,h⟩:=p
  obtain ⟨qs,l,nd,i⟩:=chooseDistinct xy m
  obtain ⟨w,v,u,t,g,_,f⟩:=h qs l i smoothForm
  refine ⟨w,v,nearVertex u,nearVertex t,g,realization g,qs,l,nd,B/Z,?_,False.elim⟩
  intro r a
  obtain ⟨p,b⟩:=strictFloor (f:=physicalMean g complete) (B:=B) (y:=y) zp xp a (i r a).1 (i r a).2
    (fun s i _=>f s (xp.trans i).le)
  exact ⟨p,(eq_div_iff zp.ne').mpr (by rwa [mul_comm])⟩

theorem longPhi (kp:1≤K) (l:0<L₁) (r:0<L₂) (large:1≤min L₁ L₂) :
    Phi K L₁ L₂≤psi K L₁ L₂:=by
  have p:0<K:=by linarith
  have s:=simpleLog kp l r
  have j:1≤max L₁ L₂:=large.trans ((min_le_left _ _).trans (le_max_left _ _))
  have h: (scaleLog K L₁ L₂)^2≤min L₁ L₂*(max L₁ L₂)^2:=by
    refine (fixedLog kp l.le r.le).trans ?_
    rw [←jointEq]
    change L₁*L₂≤L₁*L₂*max L₁ L₂
    simpa using mul_le_mul_of_nonneg_left j (show 0≤L₁*L₂ by positivity)
  unfold Phi psi
  unfold scaleLog at h
  rw [min_eq_left h]
  apply add_le_add le_rfl
  apply unquartic (by positivity)
  rw [quartic kp s.1,←Real.rpow_mul_natCast (by positivity),show (1/4:ℝ)*(4:ℕ)=1 by norm_num,
    Real.rpow_one]
  exact le_rfl

#print axioms strictGlobal
#print axioms longPhi

end Junction
end RealRestart

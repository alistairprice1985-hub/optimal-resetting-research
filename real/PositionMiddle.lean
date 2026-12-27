import PositionWitness
import PositionRoomPlan
import PositionBandChoice
import PositionBand

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem stack (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (ep:0<ε) (pj:65536≤j)
    (cut:10*j≤N) (tiny:ε*2^j≤1) (fund:(10:ℝ)^16*2^N≤PositionCap.budget K b c L₁ L₂) :
    ∃k:ℕ, 1≤k ∧ Smooth K b c L₁ L₂ (1+ε) k ∧
      ((N:ℝ)+1)*(j+1:ℝ)≤8388608*k:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have s:2≤(10:ℝ)^6*2^N:=by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=N)]
  obtain ⟨T,a₁,a₂,g,h,u⟩:=floors kp bp cp unit l r s (by linarith)
  have a:b*c≤b:=mul_le_of_le_one_right bp.le (by linarith)
  obtain ⟨k,w,v,i,m,x,y,g₁,p⟩:=PositionBand.full smoothForm complete bp cp unit kp
    g.left g.right (g.ux.trans a) (g.uy.trans a) g.lx g.ly
    (s.trans u) g.mx g.my g.cost h pj cut ep tiny
  exact ⟨k,i,⟨_,_,nearVertex x,nearVertex y,g₁,realization g₁,p⟩,by exact_mod_cast m⟩

#print axioms stack

end RealRestart.Spacing.PositionBase

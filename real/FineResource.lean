import PhysicalAttachments
import FineRoom

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

theorem cropBound (q:10^41≤x) (a:x≤10^23*(n:ℝ)) :
    ∃m:ℕ,1≤m ∧ m≤n ∧ x≤10^23*((2*m:ℕ):ℝ) ∧ ((2*m:ℕ):ℝ)≤x ∧
      (10:ℝ)^15≤((2*m:ℕ):ℝ) := by
  let m:=⌊x/10^23⌋₊
  have h : (m:ℝ) ≤ x/10^23:=Nat.floor_le (by linarith)
  have k : x/10^23<(m:ℝ)+1:=Nat.lt_floor_add_one _
  refine ⟨m,by exact_mod_cast (show (1:ℝ)≤m by linarith),
    by exact_mod_cast (show (m:ℝ)≤n by linarith),?_⟩
  push_cast
  refine ⟨by linarith,by linarith,by linarith⟩

theorem resources (kp:1≤K) (l:0<L₁) (r:0<L₂) (big:10^41≤Phi K L₁ L₂) :
    ∃ b:ℝ, ∃m:ℕ, 1≤m ∧ Phi K L₁ L₂≤10^23*((2*m:ℕ):ℝ) ∧
      ((2*m:ℕ):ℝ)≤Phi K L₁ L₂ ∧ (10:ℝ)^15≤((2*m:ℕ):ℝ) ∧
      Capacity complete b (1-b) K L₁ L₂ m := by
  obtain ⟨u,k,i,_,_⟩:=polynomialOrder kp l r
  have a:=(scorePhi kp i).2.2
  have b:=pow_le_pow_left₀ (by positivity) big 4
  obtain ⟨M,v,z,h⟩:=capacity complete kp i (by linarith)
  have d:Phi K L₁ L₂≤10^23*(M:ℝ):=by
    apply unquartic (by positivity)
    rw [mul_pow]
    linarith [show (0:ℝ)≤(M:ℝ)^4 by positivity]
  obtain ⟨m,t,w,e,c,j⟩:=cropBound big d
  exact ⟨u/2,m,t,e,c,j,h m t w⟩

#print axioms resources

end Spacing

end RealRestart

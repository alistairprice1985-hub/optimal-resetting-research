import FineLargeBound
import FineLargeScale
import SoftBarrierReal

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Prism.JunctionLink Arbor
variable {d e q b c S:ℝ} {w v z:ℝ→ℝ} {f:ℝ→ℝ}


/-- Compare the most restricted construction with both full maxima.
For the first one, the two arms restrict a common smooth function
equal to one at the attachment and on a neighborhood, the path is
flat, the junction is fixed and every separating rise is strict. -/
def LargeGrowth (K d e q:ℝ) :=
  ∃m n p:ℕ,Largest (SmoothBarrier d e K q) m ∧
    Largest (Possible K (fun x y=>x=d ∧ y=e) (Achieves q)) n ∧
    Largest (Possible K (fun x y=>x≤d ∧ y≤e) (Achieves q)) p ∧
    1≤m ∧ m≤n ∧ n≤p ∧ largeScale K d e q≤56*(m:ℝ) ∧
    (p:ℝ)≤25*largeScale K d e q

theorem largeOrder (kp:1≤K) (l:0<L₁) (r:0<L₂) (qt:2≤q) :
    LargeGrowth K L₁ L₂ q:=by
  obtain ⟨k,v,u⟩:=exponentChoice (L₁:=L₁) (L₂:=L₂) kp qt
  obtain ⟨_,t,y,c,w⟩:=relativeSmooth l r kp qt v
  let A:=SmoothBarrier L₁ L₂ K q
  let B:=Possible K (fun x y=>x=L₁ ∧ y=L₂) (Achieves q)
  let C:=Possible K (fun x y=>x≤L₁ ∧ y≤L₂) (Achieves q)
  have ab (n:ℕ) (i:1≤n) (a:A n):B n:=by
    obtain ⟨w,_,g,h,_⟩:=a
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,_,_,_,g,achieves h i⟩
  have bc (n:ℕ) (b:B n):C n:=by
    obtain ⟨d,e,⟨j,h⟩,u⟩:=b
    exact ⟨d,e,⟨j.le,h.le⟩,u⟩
  have cap (n:ℕ) (a:C n):n≤k+24:=by
    obtain ⟨d,e,⟨i,j⟩,_,_,_,_,_,g,h⟩:=a
    exact largeCount g i j qt v h
  obtain ⟨p,a⟩:=highest (T:=C) ⟨t,bc t (ab t y w)⟩ cap
  obtain ⟨n,b⟩:=highest (T:=B) ⟨t,ab t y w⟩ (fun j w=>a.2 j (bc j w))
  obtain ⟨m,h⟩:=highest (T:=A) (N:=n) ⟨t,w⟩ (by
    intro j zj
    by_cases h:1≤j
    · exact b.2 j (ab j h zj)
    omega)
  have t₀:=h.2 t w
  have i:=y.trans t₀
  refine ⟨m,n,p,h,b,a,i,b.2 m (ab m i h.1),a.2 n (bc n b.1),?_,?_⟩
  · exact (fromPower kp qt y c).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t₀) (by norm_num))
  have z:(p:ℝ)≤((k+24:ℕ):ℝ):=Nat.cast_le.mpr (cap p a.1)
  push_cast at z
  exact z.trans u
#print axioms largeOrder
end Spacing

end RealRestart

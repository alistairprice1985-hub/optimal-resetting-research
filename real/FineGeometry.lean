import PreciseCount
import PhysicalCount

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Prism.Precision Arbor
variable {E d e D b c:ℝ}

theorem geometry (kp:1≤K) (l:0<L₁) (r:0<L₂)
    (dp:0≤d) (ep:0≤e) (dl:d≤L₁) (el:e≤L₂) :
    ∃D:ℝ,0≤D ∧ K*D^2≤64*(Phi K L₁ L₂)^4 ∧
      ∀i:ℕ,(1≤D → K≤2^i) → Geometry K d e D i:=by
  letI:Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨u,k,s⟩:=indexExists complete kp l r
  have q:=(scorePhi kp s).2.1
  have v:0≤K:=by linarith
  have w:=s.cap
  have z:=s.pos
  unfold score at q
  rcases s.modes with ⟨rfl,t⟩|⟨rfl,_,_,_,h⟩
  · norm_num at q
    rcases t with a|a
    · have x:=dl.trans a.le
      have y:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp x 2) v
      exact ⟨d,dp,by linarith [show 0≤(Phi K L₁ L₂)^4 by positivity],
        fun _ _=>Or.inl ⟨rfl,x.trans w⟩⟩
    have x:=el.trans a.le
    have y:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep x 2) v
    exact ⟨e,ep,by linarith [show 0≤(Phi K L₁ L₂)^4 by positivity],
      fun _ _=>Or.inr (.inl ⟨rfl,x.trans w⟩)⟩
  refine ⟨1+((k+1:ℕ):ℝ),by positivity,?_,?_⟩
  · have a: (1+((k+1:ℕ):ℝ))^2≤4*(1+(k:ℝ))^2 :=by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]
    linarith [mul_le_mul_of_nonneg_left a v]
  intro i p
  have h₁: K≤(2:ℝ)^(k+1) ∨ d≤(2:ℝ)^(k+1) ∨ e≤(2:ℝ)^(k+1):=by
    exact h.imp id (fun v=>v.imp dl.trans el.trans)
  exact Or.inr (.inr ⟨k+1,rfl,p (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]),allow h₁⟩)
#print axioms geometry

end Spacing

end RealRestart

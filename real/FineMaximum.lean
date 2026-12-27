import FineCeiling

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Arbor

/-- The scale for a relative barrier of height 1 + ε. -/
def resolutionScale (x ε:ℝ) :=
  let E:=1+Real.log (1/ε)
  min x (E*(1+max 0 (Real.log (x/E))))

theorem resolutionScale_eq (xp:0<x) (ep:0<ε) (em:ε≤1) :
    resolutionScale x ε = law x (1-Real.log ε):=by
  have j:0<1-Real.log ε:=by linarith [Real.log_nonpos ep.le em]
  simp only [resolutionScale,one_div,Real.log_inv,← sub_eq_add_neg]
  rw [Real.log_div xp.ne' j.ne']
  rfl

/-- The largest attainable number exists, with absolute constants
    uniform in both lengths, the contrast and the barrier height. -/
def Growth (K L₁ L₂ ε:ℝ) (lengths:ℝ→ℝ→Prop) :=
    ∃ n:ℕ,Largest (Possible K lengths (Achieves (1+ε))) n ∧
      1≤n ∧ resolutionScale (Phi K L₁ L₂) ε≤10^41*(n:ℝ) ∧ (n:ℝ)≤10^28*resolutionScale (Phi K L₁ L₂) ε

theorem maximumAt (kp:1≤K) (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1)
    {lengths:ℝ→ℝ→Prop} (full:lengths L₁ L₂) (cap:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) :
    Growth K L₁ L₂ ε lengths:=by
  obtain ⟨k,i,x,t⟩:=many kp l r ep em full
  have ub (n:ℕ) (u:Possible K lengths (Achieves (1+ε)) n) :
      (n:ℝ)≤10^28*law (Phi K L₁ L₂) (1-Real.log ε):=by
    obtain ⟨d,e,p,w,v,z,b,c,g,h⟩:=u
    exact ceiling l r g (cap d e p).1 (cap d e p).2 ep em h
  obtain ⟨n,a,u⟩:=peak ⟨k,t⟩ ub
  have w:=a.2 k t
  obtain ⟨_,_,_,y⟩:=ceilingPhi kp l.le r.le
  unfold Growth
  rw [resolutionScale_eq (by linarith) ep em]
  exact ⟨n,a,i.trans w,x.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr w) (by positivity)),u⟩

/-- Two-sided resolution law for equal globally optimal rates on the
    nonnegative half-line. The same constants work for exact arm lengths
    and length caps. -/
theorem resolutionOrder (kp:1≤K) (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1) :
    Growth K L₁ L₂ ε (fun d e=>d=L₁ ∧ e=L₂) ∧ Growth K L₁ L₂ ε (fun d e=>d≤L₁ ∧ e≤L₂) :=
  ⟨maximumAt kp l r ep em ⟨rfl,rfl⟩ (fun _ _ h=>⟨h.1.le,h.2.le⟩),
   maximumAt kp l r ep em ⟨le_rfl,le_rfl⟩ (fun _ _ h=>h)⟩
#print axioms resolutionScale_eq
#print axioms maximumAt
#print axioms resolutionOrder
end Spacing

end RealRestart

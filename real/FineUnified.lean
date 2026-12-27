import FineLargeOrder
import SoftBarrierMax

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

open Arbor Prism.JunctionLink
variable {q:ℝ}

/-- Relative rise q > 1. The expressions on the two sides of two
have comparable sizes there; we use the fine expression at equality. -/
def resolution (K d e q:ℝ):=
  if q≤2 then resolutionScale (Phi K d e) (q-1) else largeScale K d e q

/-- A lower bound with unit collars, exact lengths, fixed junction
and strict rises, and an upper bound for any admissible medium
within the length caps, allowing weak rises. -/
theorem ends (kp:1≤K) (l:0<L₁) (r:0<L₂) (p:1<q) :
    (∃k:ℕ,1≤k ∧ resolution K L₁ L₂ q≤10^41*(k:ℝ) ∧ FixedSmooth K L₁ L₂ q k) ∧
    (∀n:ℕ,Possible K (fun d e=>d≤L₁ ∧ e≤L₂) (Achieves q) n →
      (n:ℝ)≤10^28*resolution K L₁ L₂ q):=by
  unfold resolution
  by_cases h:q≤2
  · rw [if_pos h]
    have u:0<q-1:=by linarith
    have v:q-1≤1:=by linarith
    have a:=smoothResolutionOrder kp l r u v
    have b:=resolutionOrder kp l r u v
    unfold Growth at b
    rw [show 1+(q-1)=q by ring] at a b
    obtain ⟨n,j,t,c,_⟩:=a.1
    obtain ⟨k,i,_,_,z⟩:=b.2
    exact ⟨⟨n,t,c,j.1⟩,fun m w=>(Nat.cast_le.mpr (i.2 m w)).trans z⟩
  rw [if_neg h]
  obtain ⟨m,n,k,a,_,b,i,_,_,c,u⟩:=largeOrder kp l r (le_of_not_ge h)
  have z:0≤(k:ℝ):=by positivity
  refine ⟨⟨m,i,?_,toFixed a.1 i le_rfl⟩,?_⟩
  · linarith [Nat.cast_nonneg (α:=ℝ) m]
  intro j t
  have y:(j:ℝ)≤k:=Nat.cast_le.mpr (b.2 j t)
  linarith

/-- For every class between the strict smooth construction and the full
regulated model within the length caps, the maximum exists and has the
stated two-sided bounds. This includes exact lengths and length caps. -/
theorem allFactors (kp:1≤K) (l:0<L₁) (r:0<L₂) (p:1<q)
    (P:ℕ→Prop)
    (lower:∀n,FixedSmooth K L₁ L₂ q n → P n)
    (upper:∀n,P n → Possible K (fun d e=>d≤L₁ ∧ e≤L₂) (Achieves q) n) :
    ∃ n:ℕ,Largest P n ∧ 1≤n ∧
      resolution K L₁ L₂ q≤10^41*(n:ℝ) ∧ (n:ℝ)≤10^28*resolution K L₁ L₂ q:=by
  obtain ⟨⟨k,i,j,t⟩,h⟩:=ends kp l r p
  obtain ⟨n,a,b⟩:=peak ⟨k,lower k t⟩ (fun n u=>h n (upper n u))
  have w:=a.2 k (lower k t)
  exact ⟨n,a,i.trans w,j.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr w) (by norm_num)),b⟩
#print axioms allFactors
end Spacing

end RealRestart

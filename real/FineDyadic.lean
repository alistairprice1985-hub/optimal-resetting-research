import FineMetric

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

variable {E:ℝ}

def window (x E:ℝ) := max 0 (Real.log x-Real.log E)

theorem binary (ex:E=1-Real.log ε) (i:0<ε) (h:ε≤1) :
    ∃p:ℕ,1≤(2:ℝ)^p*ε ∧ E≤(p:ℝ)+1 ∧ (p:ℝ)+1≤4*E :=by
  have z:=Real.log_nonpos i.le h
  let p:=⌈2*E⌉₊
  have a:2*E≤(p:ℝ):=Nat.le_ceil _
  have b:(p:ℝ)<2*E+1:=Nat.ceil_lt_add_one (by linarith)
  refine ⟨p,?_,by linarith,by linarith⟩
  apply (Real.log_nonneg_iff (by positivity : 0<(2:ℝ)^p*ε)).mp
  rw [Real.log_mul (by positivity) i.ne',Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg (α:=ℝ) p)]

theorem windowNN (x E:ℝ):0≤window x E:=le_max_left _ _

theorem wideIndex (a:1≤E) (l:0<x) (u:E≤(p:ℝ)+1) :
    ∃ j:ℕ,3≤j ∧ (j:ℝ)+1≤10*(1+window x E) ∧
      256*x^2≤(2:ℝ)^j*((p:ℝ)+1)^2:=by
  let k:=⌈4*window x E⌉₊
  have t:=windowNN x E
  have y:4*window x E≤(k:ℝ):=Nat.le_ceil _
  have v:(k:ℝ)<4*window x E+1:=Nat.ceil_lt_add_one (by positivity)
  have b:Real.log x-Real.log E≤window x E:=le_max_right _ _
  have ep:0<E:=by linarith
  have g:x^2≤(2:ℝ)^k * E^2:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨k+8,by omega,by push_cast;linarith,?_⟩
  have h:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le u 2)
    (show (0:ℝ)≤2^k by positivity)
  rw [pow_add]
  linarith

theorem longIndex (kp:1≤K) (l:1≤x) (v:K≤64*x^4) (a:1≤E) :
    ∃i:ℕ,K≤(2:ℝ)^i ∧ (i:ℝ)≤150*(E*(1+window x E)):=by
  have y:=Real.log_nonneg kp
  have kp₀:0<K:=by linarith
  have z:=Real.log_le_log kp₀ v
  have x₀:0<x:=by linarith
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at z
  push_cast at z
  have t:=Real.log_le_sub_one_of_pos (show (0:ℝ)<64 by norm_num)
  have w:=Real.log_le_sub_one_of_pos (show 0<E by linarith)
  have b:Real.log x-Real.log E≤window x E:=le_max_right _ _
  let i:=⌈2*Real.log K⌉₊
  have c:2*Real.log K≤(i:ℝ):=Nat.le_ceil _
  have d:(i:ℝ)<2*Real.log K+1:=Nat.ceil_lt_add_one (by positivity)
  refine ⟨i,?_,?_⟩
  · apply (Real.log_le_log_iff kp₀ (by positivity)).mp
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg (α:=ℝ) i)]
  linarith [mul_le_mul_of_nonneg_right a (windowNN x E),windowNN x E]
#print axioms binary
#print axioms wideIndex
#print axioms longIndex

end Spacing

end RealRestart

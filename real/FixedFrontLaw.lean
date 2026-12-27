import FixedFrontOffer
import FixedFrontLimit

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- Uniform constants all the way to the start, for short reflecting arms.
The fourth power of the count is comparable to
1 + K * min (L^2) (L*U^2/b), with L = min of the caps and U = max. -/
theorem uniformNearStart (kp:1≤K) (bp:0<b) (half:1≤2*c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤b)
    {P:ℕ→Prop} (lower:∀n,SmoothFixed b c K L₁ L₂ n → P n)
    (upper:∀n,P n → PossibleFixed b c K L₁ L₂ n) :
    (∃n:ℕ, Largest P n ∧ 1≤n ∧ 1+front K b L₁ L₂≤10^212*(n:ℝ)^4 ∧
        (n:ℝ)^4≤10^88*(1+front K b L₁ L₂)) ∧
    (∀ {w v f:ℝ→ℝ} {d e:ℝ} {n:ℕ} (g:Medium w v f b c d e K), d≤L₁ → e≤L₂ →
      Contacts (physicalMean g complete) n →
      (n:ℝ)^4≤10^88*(1+front K b L₁ L₂)) ∧
    (10^212<front K b L₁ L₂ → ∃m:ℕ,1≤m ∧
      front K b L₁ L₂≤10^212*(m:ℝ)^4 ∧ Menu b c K L₁ L₂ m):=by
  have cp:0<c:=by linarith
  obtain ⟨m,i,j,a,p⟩:=frontOffer kp bp cp unit l r sm
  have ub (n:ℕ) (h:P n) : (n:ℝ)≤10^22*fixedScale K b c L₁ L₂:=by
    obtain ⟨d,e,s,q,_,_,_,g,v⟩:=upper n h
    exact fixedUpper g bp s q v
  obtain ⟨n,best,_⟩:=peak ⟨m,lower m a⟩ ub
  have t:=best.2 m (lower m a)
  have k:0<K:=by linarith
  have j0:0≤joint L₁ L₂:=by unfold joint;positivity
  have q:0≤front K b L₁ L₂:=mul_nonneg k.le (le_min (sq_nonneg _) (div_nonneg j0 bp.le))
  have pay:=mul_le_mul_of_nonneg_right (show 1≤4*c^2 by nlinarith) q
  have s:=pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr t:(m:ℝ)≤n) 4
  have one:1≤(m:ℝ)^4:=one_le_pow₀ (by exact_mod_cast i)
  refine ⟨⟨n,best,i.trans t,by linarith,?_⟩,?_,?_⟩
  · obtain ⟨d,e,u,z,_,_,_,g,v⟩:=upper n best.1
    exact frontLimit kp bp half l r (jointMin g bp u z v)
  · intro w v f d e n g u z h
    exact frontLimit kp bp half l r (contactMin g bp u z h)
  intro big
  refine ⟨m,i,by linarith,?_⟩
  rcases p with rfl|p
  · norm_num at j;linarith
  exact p

#print axioms uniformNearStart

end Junction
end RealRestart

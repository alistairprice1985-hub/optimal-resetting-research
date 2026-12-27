import TailLower
import TailUpper
import TailDescent
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

/-- A single factor-two drop buys a bound for the whole later stationary
list. The members need not have the same value or the same type. -/
theorem pairAfterDrop (hc : CompleteUnit R) (hk : 1≤K)
    (p₀ : Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)
    (hr : 0<r) (eq : 2*(φ₁ r+φ₂ r)=3) (hz : 0<Z) (ze : Z^2=K*r)
    (ub : Z^2≤384*K) (v : Focus F n K Z r G)
    (sp : 0<s) (sh : s<h) (hh : h≤r)
    (scale : 8*s*M*d*e=b*c) (cost : 0≤M*d*e)
    (roots : Roots (Stationary F) n r τ)
    (edge : ∀ i,i<n → h≤τ i) (pos : (P 0).v<F 0 s)
    (drop : F 0 s-(P 0).v≤2*(F 0 s-F 0 h)) :
    b*c*(n:R)^4≤10^25*(M*d*e) := by
  have k : 0<K := by grind
  have sr : s≤r := by grind
  obtain ⟨t,st,th,large⟩ := descent hc (v.ladder (n+1)) sp sh
    (show 0<F 0 s-(P 0).v by grind) drop
  have tp := lt_trans sp st
  obtain ⟨w,wp,we⟩ := positiveRoot hc (mul_pos k tp)
  have wz : w≤Z := Count.ordered wp hz (by
    rw [we,ze]; exact mul_le_mul_of_nonneg_left (by grind) (le_of_lt k))
  obtain ⟨u,band,sc⟩ := place hc k wz wp we ze roots
    (fun i hi=>le_trans (le_of_lt th) (edge i hi))
  let q := s*(4:R)⁻¹
  have qp : 0<q := mul_pos sp (inv_pos_iff.mpr (by grind))
  have qs : 4*q=s := by
    have := Field.mul_inv_cancel (show (4:R)≠0 by grind)
    unfold q;grind
  obtain ⟨a,ap,ak⟩ := positiveRoot hc (mul_pos k qp)
  have ae : 4*a^2=K*s := by rw [ak,←qs];grind
  have l : 2*a≤w := Count.ordered (by grind) wp (by
    have := mul_le_mul_of_nonneg_left (le_of_lt st) (le_of_lt k)
    grind)
  have az : a≤Z := by grind
  obtain ⟨p,g,i,j,x,y,C⟩ := centerExists p₀ hc k sp (show 0<2*a by grind)
    (show (2*a)^2=K*s by grind)
  have price := quarterCompare ap ae ak az qp (fun v hv=>C.axis p₀ hc k hv)
    (C.bound p₀ hc hk hr eq sp sr (by grind) hz (by grind) ze)
  obtain ⟨p',g',i',j',x',y',D⟩ := centerExists p₀ hc k qp ap ak
  obtain ⟨f₁,an⟩ := D.regular (n+3)
  have bd := D.bound p₀ hc hk hr eq qp (show q≤r by grind) ap hz ak ze
  have low : 0≤F 0 q-(P 0).v := by
    have va := magReal (le_of_lt ap)
    have m := bd (real a) (show a≤4*a by grind) (by grind)
    have mm := le_trans (magNN _) m
    rw [va] at mm
    have w : 0<256*a*a*(a^2)⁻¹ := mul_pos (mul_pos (mul_pos (by grind) ap) ap)
      (inv_pos_iff.mpr (square ap))
    exact (mul_le_mul_iff_of_pos_left (power_pos w 105)).mp (by
      rw [Semiring.mul_zero];exact mm)
  obtain ⟨N,cost₁,bl⟩ := lowerWeight hc k ap l wz ae we sp (v.ladder _) an
    (fun s hs => D.axis p₀ hc k hs) low (by grind) price large bd band roots sc
  exact tailFourth k ap scale cost ae ub
    (tailWeighted hc k ap (by grind) wz v roots band sc cost₁ bl)

#print axioms pairAfterDrop

end Horizon
end Prism

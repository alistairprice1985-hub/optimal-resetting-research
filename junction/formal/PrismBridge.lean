import PrismMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

open Witness
def tinyOrder (n : Nat) := 4*n+16000

theorem firstCost (ha : 200000≤A) (l : 1+(k:R)≤D) :
    (((tinyOrder (order (k+13) 16004)+(k+13)):Nat):R)≤A*D := by
  have := Moments.cast_nn (R:=R) k
  have := mul_le_mul_of_nonneg_right ha (show 0≤D by grind)
  unfold tinyOrder order
  simp only [Semiring.natCast_add,Semiring.natCast_mul]
  grind

theorem remoteProbe {W : Tree R} (p : Arbor.Family c b d e W)
    (hc : CompleteUnit R) (hk : 1≤K) (hs : 0<s) (h : Peak e (K⁻¹*s) W.side X)
    (pc : 0<c) (j : 1≤2^k*c) (N : Nat) :
    Probe (Witness.normalized K p.moment) N s (2^k*(c+X)) := by
  have t := mul_pos (inverseScale hk).1 hs
  obtain ⟨a,l⟩ := (p.series _ t).current N
  have x := h.inside.1
  have u := Moments.power_pos (show (0:R)<2 by grind) k
  apply probeQuadrature hs (mul_pos u (show 0<c+X by grind))
  rw [←show pw (2^k*(c+X)) s (N+1)=2^k*(c+X)*(2*s)^(N+1) from rfl,scaledPw hk]
  have z := mul_le_mul_of_nonneg_left (a.sidePeak hc t l h N (le_refl _)) (le_of_lt u)
  unfold pw at z ⊢
  exact le_trans j (le_trans z (by unfold Arbor.Family.moment; grind))

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀
theorem Physical.bridge (hc : CompleteUnit R) (hk : 1≤K)
    (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r) (hz : 1≤Z)
    (ha : 12800≤A) (hd : 1≤D) (l : Allowed e K k) (h : ((N+(k+13):Nat):R)≤A*D) (pc : 1≤2^N*c)
    (v : 0<a) (cut : 32000*a^2=1) (mode : Mode e (K⁻¹*a^2) w₂) (n : Nat) :
    Bridge.Long m n K Z A D := by
  have y := DiskProof.square v
  have t := mul_pos (inverseScale hk).1 y
  have ct := scaleCut hk cut
  have p := p₀.problem hc hk ct
  obtain ⟨X,i,g⟩ := mode.peak hc t p.graph.side.floor
  obtain ⟨T⟩ := p.graph.family hc
  obtain ⟨Y,low⟩ := p.low hc hk T n (Or.inr mode)
  have b₁ := capX hk y (Or.inl cut) l i.inside.2 g
  obtain ⟨f,e₀,r₀⟩ := primal p₀ hc hk hr w j eq hz v cut ha n (order (N+(k+13)) 4480)
  have direct : Direct m T.moment f K Z a A n (N+(k+13)) :=
    ⟨1,(2^80)^28,2^N*(c+X),28,4480,e₀,cut,r₀,p₀.solution.2 _,T.ladder hc _,
      p₀.upperAt hc (by grind) y (by grind),by
        have := mul_le_mul_of_nonneg_left (show a^2≤1 by grind) (le_of_lt y)
        grind,remoteProbe T hc hk y i p₀.solution.1.lengths.2.1 pc _,by
        obtain ⟨u,v,o,_⟩ := p₀.solution.1.lengths
        rw [Semiring.pow_add]
        exact mul_le_mul_of_nonneg_left (by grind) (High.pow_nn (by grind) _)⟩
  have slow : Witness.Slow m n K Z A D := ⟨a,_,c,Y,T.moment,f,N+(k+13),h,low,Or.inl direct⟩
  exact slow.long hc hk ha hd

#print axioms Physical.bridge

end Prism

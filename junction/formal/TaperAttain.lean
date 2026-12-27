import TaperIndex
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R} {E₀ : R → R}

def Attain (hc : CompleteUnit R) (K L₁ L₂ u A : R) :=
  ∃ w v : R → R, ∃ g : Medium flat w v (u/2) (1-u/2) L₁ L₂ K,
    ∃ qs : List R,qs.Nodup ∧ (∀ r∈qs,Global (physicalMean g hc) r) ∧
      1≤qs.length ∧ A≤10^161*(qs.length:R)^4

theorem castFour (h : 1≤m) : (1:R)≤(m:R)^4 := by
  have i:=natCast_le_natCast_of_le (R:=R) 1 m h
  rw [Semiring.natCast_one] at i
  have j:=DiskProof.powWeak zero_le_one i 4
  rw [Semiring.one_pow] at j
  exact j

theorem achieve (hc : CompleteUnit R) (kp : 1≤K) (ix : Index K L₁ L₂ u k) :
    Attain hc K L₁ L₂ u (score K u k) := by
  obtain ⟨E,exp⟩:=Switch.BM.existsExp hc
  have h : 2*(u/2)=u := by
    rw [Field.div_eq_mul_inv,show 2*(u*(2:R)⁻¹)=2*(2:R)⁻¹*u by grind,
      Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have a:=ix.pos
  have j:=ix.cap
  have r : k=0 ∨ 2*(u/2)=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤L₁ ∧ (2:R)^k≤L₂ := by
    rcases ix.modes with ⟨p,_⟩ | ⟨p,l,b,e,_⟩
    · exact Or.inl p
    exact Or.inr ⟨h.trans p,l,b,e⟩
  obtain ⟨w,v,g,qs,i,s,l,b⟩:=lowerCount (b:=u/2) (c:=1-u/2) hc exp kp
    (by grind) (by grind) (by grind) (by grind) (by rw [h];exact ix.l) (by rw [h];exact ix.r) r
  refine ⟨w,v,g,qs,i,s,l,?_⟩
  have p := castFour (R:=R) l
  unfold score
  rw [show K*u^2*(1+(k:R))^2=4*(K*(u/2)^2*(1+(k:R))^2) by
    conv => lhs;rw [←h]
    grind]
  grind (ematch := 0)

#print axioms achieve

end Optical.Taper

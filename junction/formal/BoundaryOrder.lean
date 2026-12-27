import BoundaryRange
import SmoothOrder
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
namespace Boundary
open Depth
variable {qs : List R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R}
omit [Euclidean R] in
theorem allCounts (hc : CompleteUnit R) (kp : 1≤K) (ix : Index K L₁ L₂ u k)
    (large : 10^161<score K u k) :
    ∃M:Nat,1≤M ∧ score K u k≤10^89*(M:R)^4 ∧
      ∀m:Nat,1≤m → m≤M → Boundary.Available hc (u/2) (1-u/2) K L₁ L₂ m := by
  letI : Euclidean R:=Classical.choice (metric hc)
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
  have f : score K u k=1+4*(K*(u/2)^2*(1+(k:R))^2):=by
    unfold score
    conv => lhs;rw [←h]
    grind
  obtain ⟨M,i,l,v⟩:=Boundary.ample (b:=u/2) (c:=1-u/2) hc exp kp (by grind)
    (by grind) (by grind) (by grind) (by rw [h];exact ix.l) (by rw [h];exact ix.r) r (by grind)
  have p:=castFour (R:=R) i
  exact ⟨M,i,by grind (ematch := 0),v⟩
#print axioms allCounts
end Boundary

end Optical.Taper

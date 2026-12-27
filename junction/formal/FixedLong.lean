import FixedLongFunds
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

/-- A pair of full-sized branches, including junctions strictly
to the far side of the midpoint. -/
theorem longFrame (exp : Switch.BM.Exponential E₀) (bp : 0<b) (cp : 0<c)
    (unit : b+c=1) (kp : 1≤K) (dim : 2≤n) (low : 1≤H) (hi : H^3≤(n:R))
    (span : E₀ (H/4)≤(n:R)) (l₁ : E₀ (H/4)≤L₁) (l₂ : E₀ (H/4)≤L₂)
    (capacity : 10^76*(n:R)^4≤K*(b*c)^2*H^2) :
    Frame E₀ false n b c L₁ L₂ K := by
  obtain ⟨s,D,d,t,h,B,w⟩ := Growth.make dim low hi
  have spanEq : 2*s=H/4 := by
    rw [Field.div_eq_mul_inv,←w.span,show 8*s=2*s*4 by grind,
      Semiring.mul_assoc,Field.mul_inv_cancel (show (4:R)≠0 by grind),Semiring.mul_one]
  rw [←spanEq] at span l₁ l₂
  have bc:=mul_pos bp cp
  have y : b*c≤b := by
    have :=mul_le_mul_of_nonneg_left (show c≤1 by grind) (le_of_lt bp)
    grind
  have cap : 10^76*(n:R)^4≤K*b^2*H^2 := by
    apply le_trans capacity
    apply mul_le_mul_of_nonneg_right _ sq_nonneg
    apply mul_le_mul_of_nonneg_left _ (show 0≤K by grind)
    have :=mulWeak (le_of_lt bc) (le_of_lt bc) y y;grind
  obtain ⟨i,j⟩:=longShelf bp (by grind) (exp.pos _) l₁
  obtain ⟨u,v⟩:=longShelf bc (by grind) (exp.pos _) l₂
  have one : (0:R)<1:=by grind
  obtain ⟨L,l,g,z⟩:=largeEnough bp one one w.dp B n
  have o : Setup false n 1 1 1 H s D d t h B d s B L b := by
    refine ⟨w,one,le_refl _,by grind,by grind,?_,by grind,one,le_refl _,
      Or.inl ⟨rfl,rfl,rfl,rfl⟩,bp,l,g,z⟩
    have :=w.length
    have :=w.sp
    grind
  refine ⟨1,1,1,H,s,D,d,t,h,B,d,s,B,L,b⁻¹,(b*c)⁻¹,1,o,le_refl _,by grind,
    ?_,?_,i,u,longFloor w exp span,Or.inr rfl,j,v,longPay w bp cap,?_⟩
  · change b*1*b⁻¹=1
    rw [Semiring.mul_one,Field.mul_inv_cancel (by grind)]
  · change b*c*1*(b*c)⁻¹=1
    rw [Semiring.mul_one,Field.mul_inv_cancel (by grind)]
  have :=longPay w bc capacity
  grind

#print axioms longFrame

end Optical.Taper.Fixed

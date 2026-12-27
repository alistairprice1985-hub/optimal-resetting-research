import SoftBarrierInstall
import Robust

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace SoftBarrier
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

/-- Turn the large-barrier chart into a quantitatively open condition.
Choosing 1000 q δ = A gives slopes separated from both faces. -/
theorem largeMargin (y : Chart Z K k q A θ F) (p : 2≤q) (j : 0<δ)
    (eq : 1000*q*δ=A) : Margin Z K k q (105*δ) δ θ F := by
  have a := mul_le_mul_of_nonneg_right p (le_of_lt j)
  constructor
  · intro r l t
    have := y.wall r l t
    grind (ematch := 0)
  intro i l h
  obtain ⟨r,u,v⟩ := y.dip i l h
  have g : F r<100*δ := (mul_lt_mul_iff_of_pos_left (by grind : 0<10*q)).mp
    (by grind (ematch := 0))
  exact ⟨r,u,by grind⟩

theorem nested (design : Boundary.Design R) (hc : CompleteUnit R)
    (bp : 0<b) (sm : 2*b≤1) (unit : b+c=1)
    (left : 2*b≤X) (right : 2*b≤Y) (kp : 1≤K) (l : 1≤k) (v : 2≤q)
    (budget : (4096*q)^(2*k)≤K*b^2) :
    ∃ w F, design.accepts w ∧ Physical hc b c X Y K w F ∧ Ridge k q F := by
  obtain ⟨Z,p⟩ := scales l bp sm kp v budget
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := route hc bp (show b≤c by grind) unit
  obtain ⟨δ,j,t⟩ := splitTol (mul_pos (mul_pos p.kp bp) d.last) (show 0<1000*q by grind)
  have a : Ripple.Bands Z K k := ⟨p.kp,p.pos,p.drop,fun h => p.under h⟩
  refine install (U₀:=stack Z (1024*q) K k) (T:=105*δ) design d
    (by grind) (by grind) kp j a (fun _ h => p.segment hc (by grind) h) ?_ ?_
  · intro θ η x h y
    exact p.lipschitz h y
  exact fun _ _ _ z => largeMargin (p.chart d left right z) v j t

def Valid (design : Boundary.Design R) (w : R → R) :=
  w=(fun _ => 1) ∨ design.accepts w

theorem obtainList (design : Boundary.Design R) (hc : CompleteUnit R)
    (bp : 0≤b) (sm : 2*b≤1) (unit : b+c=1) (left : 2*b≤X) (right : 2*b≤Y)
    (kp : 1≤K) (v : 2≤q) (l : 1≤k) (a : k=1 ∨ q^(26*k)≤K*b^2) :
    ∃ w F, Valid design w ∧ Physical hc b c X Y K w F ∧ Selected k q F := by
  rcases a with e₀ | w₀
  · subst k
    obtain ⟨f,p,i⟩ := single hc bp (by grind : 0<c) unit (by grind : 0≤X)
      (by grind : 0≤Y) kp q
    exact ⟨_,f,.inl rfl,p,i⟩
  have h : 0<b := by
    by_cases z : b=0
    · rw [z] at w₀
      have := power_pos (show 0<q by grind) (26*k);grind
    grind
  obtain ⟨w,f,i,t,p⟩ := nested design hc h sm unit left right kp l v (le_trans (pay v k) w₀)
  exact ⟨_,f,.inr i,t,p.selected⟩

theorem large (design : Boundary.Design R) (hc : CompleteUnit R)
    (lo : 0≤L) (hi : L≤1) (left : L≤X) (right : L≤Y) (kp : 1≤K) (v : 2≤q) :
    ∃ b c, 2*b=L ∧ b+c=1 ∧ ∃ k:Nat, 1≤k ∧ 1+K*L^2≤q^(55*k) ∧
      ∃ w F, Valid design w ∧ Physical hc b c X Y K w F ∧ Selected k q F := by
  obtain ⟨b,g⟩ : ∃ b, 2*b=L := by
    refine ⟨(2:R)⁻¹*L,?_⟩
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  obtain ⟨k,l,j,i⟩ := cover hc v (K*b^2)
  have t := count v l j
  refine ⟨b,1-b,g,by grind,k,l,?_,obtainList design hc (by grind) (by grind)
    (by grind) (by grind) (by grind) kp v l i⟩
  rw [←g]
  grind

#print axioms large
end SoftBarrier

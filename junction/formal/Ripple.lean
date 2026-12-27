import RippleLarge
import RipplePhysical
import Robust

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

theorem weaken (p : 0<ε) (l : 1+ε≤q) (sel : Robust.Selected k q F) :
    Robust.Selected k (1+ε) F := by
  obtain ⟨s,m,z⟩ := sel
  refine ⟨s,m,?_⟩
  intro i j h y
  obtain ⟨a,x,b,c,r⟩ := z i j h y
  refine ⟨a,x,b,c,?_⟩
  by_cases t : 0≤F (s i)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right l t) r
  obtain ⟨u,v⟩ := m i (by omega)
  have := v x (by grind)
  have := mul_pos p (show 0< -F (s i) by grind)
  grind

/-- Small relative barriers with simultaneous dyadic size and precision indices. -/
theorem small (hc : CompleteUnit R) (lo : 0≤L) (hi : L≤1) (left : L≤X) (right : L≤Y)
    (kp : 1≤K) (p : 0<ε) (u : ε≤1) (band : 1≤K*L^2*ε^10)
    (h : (2:R)^j≤K*L^2) (v : ε*(2:R)^n≤1) :
    ∃ b c k w F, 2*b=L ∧ b+c=1 ∧ 1≤k ∧ (j+1)*(n+1)≤8388608*k ∧
      Robust.Physical hc b c X Y K w F ∧ Robust.Selected k (1+ε) F := by
  by_cases r : 65536≤n
  · obtain ⟨M,u,B,b,α,D,m,k,bl,bk,af,kl,len,pl⟩ := many hc p v band h r kp lo hi
    obtain ⟨w,F,phys,ridge⟩ := pl.construct hc (by grind) (show b+(1-b)=1 by grind)
      (show 2*b≤X by grind) (show 2*b≤Y by grind)
    rw [bk] at phys
    exact ⟨b,1-b,k,w,F,bl,by grind,kl,len,phys,weaken p (by grind) ridge.selected⟩
  obtain ⟨b,c,bl,unit,k,kl,t,w,F,phys,sel,_⟩ := Robust.large hc lo hi left right kp (le_refl 2)
  refine ⟨b,c,k,w,F,bl,unit,kl,?_,phys,weaken p (by grind) sel⟩
  have z := pow_reflect (a:=(2:R)) (m:=j) (n:=55*k) (by grind) (by grind)
  have := Nat.mul_le_mul (show j+1≤56*k by omega) (show n+1≤65536 by omega)
  omega

#print axioms small
end Ripple

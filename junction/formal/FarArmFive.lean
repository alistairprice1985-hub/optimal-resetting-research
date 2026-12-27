import FarArmDifferential
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem upQuad (l : a<b) (k : b<x)
    (i : 8*a^2+A*a+B=0) (j : 8*b^2+A*b+B=0) :
    0<8*x^2+A*x+B := by
  have t : 8*(a+b)+A=0:=by
    apply le_antisymm <;>apply (mul_le_mul_iff_of_pos_left (show 0<b-a by grind)).mp <;>grind
  have :=congrArg (fun y=>y*(x-b)) t
  have :=mul_pos (show 0<x-b by grind) (show 0<x-a by grind)
  grind

def RisingThree (G : R → R) := ∀ a b x,a<b → b<x → G a=0 → G b=0 → 0<G x

theorem five (hc : CompleteUnit R) (d₁ : Short.D F f) (d₂ : Short.D f g)
    (d₃ : Short.D g G) (top : RisingThree G)
    (a₀ : F 0=0) (b₀ : f 0=0) (pt : 0<t) (ph : t<h)
    (v : F t=0) (ah : F h=0) (bh : f h=0) (k : h<x) : 0<F x := by
  obtain ⟨a,l,m,n⟩:=d₁.rolle hc (le_refl 0) pt (a₀.trans v.symm)
  obtain ⟨b,z,w,u⟩:=d₁.rolle hc (le_of_lt pt) ph (v.trans ah.symm)
  obtain ⟨c,i,j,p⟩:=d₂.rolle hc (le_refl 0) l (b₀.trans n.symm)
  obtain ⟨d,r,s,q⟩:=d₂.rolle hc (le_of_lt l) (lt_trans m z) (n.trans u.symm)
  obtain ⟨e,o,y,t₀⟩:=d₂.rolle hc (by grind) w (u.trans bh.symm)
  obtain ⟨α,_,a₁,a₂⟩:=d₃.rolle hc (le_of_lt i) (lt_trans j r) (p.trans q.symm)
  obtain ⟨β,b₁,b₂,b₃⟩:=d₃.rolle hc (by grind) (lt_trans s o) (q.trans t₀.symm)
  have h₀ : 0≤h:=by grind
  apply rise hc d₁ h₀ k ah
  intro y₀ hy _
  apply rise hc d₂ h₀ hy bh
  intro x₀ hx _
  apply rise hc d₃ (by grind) (lt_trans y hx) t₀
  intro t' l' _
  exact top α β _ (lt_trans a₁ b₁) (lt_trans b₂ l') a₂ b₃
#print axioms five

end FarArm


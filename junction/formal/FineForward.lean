import FineResponse
import TaperBand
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

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

variable {mode : Boundary.Design R}
open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar Box)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}
variable {F₀ : Nat → Nat → R}

theorem powerPrice (v : Supply n s d t α ε e) (np : 0<n) :
    800*ε≤e ∧ 200*ε≤1 := by
  have j:=High.pow_mono (show (1:R)≤17 by grind) (show 1≤n+1 by omega)
  have :=mul_le_mul_of_nonneg_right j (le_of_lt v.eps)
  have i:=High.pow_mono (show (1:R)≤2 by grind) (show 8≤120*n by omega)
  have :=mul_le_mul_of_nonneg_left i (le_of_lt v.eps)
  have :=v.eps;have :=v.lens;have :=v.charge
  constructor <;> grind

theorem forward (g : Growth n H s D d t h B)
    (a : band d n y) (b : 0≤y) (v : 10000*(n:R)≤d*L) :
    1≤axis d y*d ∧ 2≤axis d y ∧ axis d y≤L := by
  have o:=insideAxis g.dp a
  have i:=o.range
  have m:=o.project
  have k:=(o.bandIff.mp a)
  have :=mul_nonneg (le_of_lt (mul_pos (show 0<axis d y by grind) g.dp)) b
  have :=mul_le_mul_of_nonneg_left g.tiny (show 0≤axis d y by grind)
  exact ⟨by grind,by grind,(mul_le_mul_iff_of_pos_left g.dp).mp (by grind)⟩

theorem scaledResponse (j : 0<c) (j₁ : c≤1) (o : Axis d y x) (hr : 0≤r)
    (eq : B*r=x^2-1) (bp : 0<B) (v : x≤L) (u : 1≤x*d)
    (w : Supply n s d t α ε e) (F₂ : Boundary.Shell G₀ c⁻¹ Y B K b mode) :
    c*F₂.Y (fun _ => 0) r-(x-1)≤97*x*ε := by
  have i:=o.range
  have h:=response F₂ (Deck.null (by have :=G₀.zp;grind))
    hr bp (le_of_lt i) v eq o.project w u
  rw [zeroMask] at h
  have pl:=le_of_lt j
  have e₀:=Field.mul_inv_cancel (show c≠0 by grind)
  have : c*c⁻¹*(x-1)=x-1 := by rw [e₀,Semiring.one_mul]
  have : c*c⁻¹*ε=ε := by rw [e₀,Semiring.one_mul]
  have :=mul_le_mul_of_nonneg_left h pl
  have :=mul_le_mul_of_nonneg_right j₁ (le_of_lt (mul_pos (show 0<x by grind) w.eps))
  have :=mul_le_mul_of_nonneg_right (le_of_lt i) (le_of_lt w.eps)
  grind (ematch := 0)
#print axioms scaledResponse
end Fine

end Optical.Taper

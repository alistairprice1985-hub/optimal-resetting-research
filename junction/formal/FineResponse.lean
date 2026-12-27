import BoundaryLower
import FineLoss
import TaperGuards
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

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}

theorem rawResponse (F₁ : Join.Family G₀ D X B K) (hp : Deck (2*n) (64*(t*α)) p)
    (hr : 0≤r) (bp : 0<B) (l : 1≤x) (j : x≤L) (eq : B*r=x^2-1) (f : x*d*(1-y)=1+y)
    (w : Supply n s d t α ε e) (i : 1≤x*d) :
    F₁.Y p r-D*(x-1)*(1+(1+y)*read p (2*n) y)≤96*x*(ε/2)+D*(ε/2) := by
  obtain ⟨v,gv,ev⟩ := Join.anchor G₀.setup.dp hp.1
  have g := covered hp (le_of_lt G₀.setup.dp) G₀.d1 G₀.hn G₀.zp
  have u : real y*(real 1+real d*real x)=real d*real x-real 1 := by
    apply Bridge.ext <;> simp <;> grind
  have I:=F₁.installed p hp
  obtain ⟨H₀,v₀⟩:=Lens.arm I.arm.complete I.arm.speed (le_of_lt I.arm.len)
  obtain ⟨h₀,m⟩:=attenuation G₀ w i
  have b₀:=magReal (show 0≤x by grind)
  have h : 0≤(real x*real x-real 1).re := by
    simp;have :=mul_nonneg (le_of_lt bp) hr;grind
  have n₀ := I.disk G₀.setup g (z:=real x) l (by rw [b₀];exact j) u gv ev G₀.kp
    (by rw [b₀];exact l) bp h (by rw [realRe];grind) v₀
  have z₀ : real B⁻¹*(real x*real x-real 1)=real r := Lens.rate_real eq bp
  rw [z₀,I.value (F₁.solver p hp) v₀ hr,b₀,realRe] at n₀
  have k:=le_trans (coordinates _).1.2 n₀
  rw [subRe,realRe,maskAt hp.1,Join.transfer f] at k
  rw [F₁.Yeq hp]
  unfold read
  have :=mul_le_mul_of_nonneg_left h₀ (show 0≤x by grind)
  grind (ematch := 0)
open Short.Vol Short.RI
variable {mode : Boundary.Design R}
theorem response (F : Boundary.Shell G₀ D X B K b mode) (hp : Deck (2*n) (64*(t*α)) p)
    (hr : 0≤r) (bp : 0<B) (l : 1≤x) (j : x≤L) (eq : B*r=x^2-1) (f : x*d*(1-y)=1+y)
    (w : Supply n s d t α ε e) (i : 1≤x*d) :
    F.Y p r-D*(x-1)*(1+(1+y)*read p (2*n) y)≤96*x*ε+D*ε := by
  have a:=rawResponse F.base hp hr bp l j eq f w i
  rw [F.base.Yeq hp] at a
  rw [F.Yeq hp]
  obtain ⟨v⟩:=solverExists (F.raw p hp)
  have g:=F.left
  have u:=smoothReal (F.solver p hp) v hr eq F.bp l j F.bound
    (by intro x hx;have :=F.close p hp x hx;grind)
  rw [physicalResponse (F.base.solver p hp) v (inv_pos_iff.mpr g) rfl hr] at u
  have u₁:=mul_le_mul_of_nonneg_left u (le_of_lt g)
  have u₂:=congrArg (fun z => z*(r*(F.base.solver p hp).model.rho r))
    (Field.mul_inv_cancel (show b≠0 by grind))
  have y₁:=mul_le_mul_of_nonneg_right F.right
    (mul_nonneg (le_of_lt G₀.ep) (show 0≤x-1 by grind))
  have :=mul_le_mul_of_nonneg_right F.dp (le_of_lt G₀.ep)
  have :=mul_le_mul_of_nonneg_right l (le_of_lt G₀.ep)
  have :=G₀.ep
  have i₀ : ε=2*(ε/2) := by grind
  have :=congrArg (fun q => 96*x*q+D*q) i₀
  dsimp only at u₂ this
  grind (ematch := 0)

#print axioms response
end Fine

end Optical.Taper

import PositionFineDecay
import FineResponse

/-! Real rates along the calibrated part of a finite reflecting arm.
The interpolation disk itself can stop short of the outer centres. -/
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

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

open DiskProof Correct.Barrier Lattice

variable {js : List (Tile R)} {w₀ : R → R}

theorem raw (hp : Deck (2*n) (64*z) p) (plan : End.Virtual G₀ p B X js)
    (fit : End.EndFitted B T (X-width js) js w₀) (room : width js≤X) (st : 1≤T)
    (tiny : ε*2^(120*n)≤1) (cells : 120*(n:R)*d≤s)
    {seg : Segment w₀ X T} (sol : Solver seg)
    (hr : 0≤r) (bp : 0<B) (l : 1≤x) (j : x≤L)
    (eq : B*r=x^2-1) (f : x*d*(1-y)=1+y) (i : 1≤x*d) :
    r*sol.model.rho r-(x-1)*(1+(1+y)*Taper.read p (2*n) y) ≤
      97*x*precision n := by
  have hc:=seg.complete
  have g:=covered hp (le_of_lt G₀.setup.dp) G₀.d1 G₀.hn G₀.zp
  obtain ⟨v,gv,ev⟩:=Join.anchor G₀.setup.dp hp.1
  have u : real y*(real 1+real d*real x)=real d*real x-real 1 := by
    apply Bridge.ext <;>simp <;>grind
  have o : 0≤(real x*real x-real 1).re := by
    simp;have :=mul_nonneg (le_of_lt bp) hr;grind
  obtain ⟨H₀,a⟩:=Lens.arm hc seg.speed (le_of_lt seg.len)
  obtain ⟨F,G,sol₀,b₀,b₁,m⟩:=a.scaled bp o
  have st₀ : Density (X-width js) (fun _ => T) := ⟨regularC _,fun _ _ => st⟩
  obtain ⟨A,H,sol₁,c₀,c₁⟩:=Lens.neumann hc (show 0≤X-width js by grind) st₀ bp o
  have b:=G₀.setup
  obtain ⟨W,w₀,w₁,h⟩:=Lens.phase (z:=real x) hc b.exp
    (le_of_lt (mul_pos b.clock.pos b.dp)) (by rw [realRe];grind)
  have a₁:=attenuate G₀ cells i
  have a₂ : 16*mag (W 0)^G₀.k≤1 := by
    rw [h,realRe]
    have :=(Lens.dyadic (R:=R) n G₀.hn).1
    unfold precision at a₁
    grind (ematch := 0)
  have a₃:=magReal (show 0≤x by grind)
  have left := le_trans b.k1 (show 1≤(real x).re by rw [realRe];exact l)
  have w : ∀ J∈js, Phase J (real x) (W 0) :=
    fun J s => (plan.certificate.clock J s).transfer hc b.exp
      (plan.certificate.structureOK.2.length J s) w₀ w₁
  have span : width js+(X-width js)=X := by grind
  have t₀:=End.disk hc b g left (by rw [a₃];exact j) u gv ev h zero_le_one
    plan.certificate G₀.kp (by rw [a₃];exact l) a₂ fit (fun _ _ _ => rfl) bp
    (by grind) (by grind) w (F:=F) (G:=G) (by rw [span];exact sol₀) sol₁ b₀
    (by rw [span];exact b₁) c₀ c₁
  have z₀ : real B⁻¹*(real x*real x-real 1)=real r := Lens.rate_real eq bp
  obtain ⟨_,p₀,p₁,p₂,p₃⟩ := sol.traces hr
  rw [←m,z₀,a.physical hc (le_of_lt seg.len) hr p₀ p₁ p₂,p₃,a₃,h,realRe] at t₀
  have q:=le_trans (coordinates _).1.2 t₀
  rw [subRe,realRe,maskAt hp.1,Join.transfer f] at q
  have v:=reserve tiny
  have :=mul_le_mul_of_nonneg_left a₁ (show 0≤x by grind)
  have :=mul_le_mul_of_nonneg_right l (le_of_lt (precisePos (R:=R) n))
  unfold Taper.read
  grind (ematch := 0)

#print axioms raw

end Precise
end Optical.Taper.Fixed


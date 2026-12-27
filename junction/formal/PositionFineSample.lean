import FixedFactory
import FineTuned

/-! Readout for both orientations. The profile coefficients may vary only
on the short arm. The law and positivity statements use the actual medium. -/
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

open Fine Prism.JunctionLink Arbor

def Realized (mode : Boundary.Design R) (hc : CompleteUnit R) (b c L₁ L₂ K : R)
    (M : R → R) : Prop :=
  ∃ w v : R → R, mode.accepts w ∧ mode.accepts v ∧
    ∃ md : Medium flat w v b c L₁ L₂ K, Result md hc M

def Sample (mode : Boundary.Design R) (hc : CompleteUnit R) (b c L₁ L₂ K Z B : R)
    (M : R → R) : Prop :=
  Realized mode hc b c L₁ L₂ K M ∧ Slide (costDifference Z B M) B ∧
    ∃ g,Short.D (costDifference Z B M) g

theorem record (hc : CompleteUnit R) (bp : 0<b) (cp : 0<c) (unit : b+c=1)
    (kp : 1≤K) (zp : 0<Z) (B : R)
    (i : Segment f L₁ K) (j : Segment F L₂ K)
    (v : mode.accepts f) (w : mode.accepts F)
    (z : ∀ r,0≤r → Mean flat f F b c L₁ L₂ r (M₀ r)) :
    Sample mode hc b c L₁ L₂ K Z B M₀ := by
  have md : Medium flat f F b c L₁ L₂ K :=
    ⟨⟨uniform R,i.speed,j.speed⟩,⟨fun _ _ => kp,i.upper,j.upper⟩,le_of_lt bp,cp,
      unit,le_of_lt i.len,le_of_lt j.len⟩
  have u:=Prism.JunctionLink.ofSpatial hc md z
  refine ⟨⟨f,F,v,w,md,u⟩,?_,differentiable u _ _⟩
  intro x y l m
  have :=mul_le_mul_of_nonneg_left
    (incMean hc md (fun r j => z r (le_of_lt j)) l m) (le_of_lt zp)
  unfold costDifference;grind (ematch := 0)

variable {U : (Nat → R) → Nat → R} {V₁ : (Nat → R) → R → R}
theorem samples (hc : CompleteUnit R) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (kp : 1≤K)
    (path : Path b c (kernel hc (uniform R))
      (kernel hc (regSuffix (uniform R) (le_of_lt bp) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (A : ShortArm G₀ κ₁ (first rev L₁ L₂) B K e₀ mode)
    (T : LongArm G₀ κ₂ (last rev L₁ L₂) B K e₀ q mode)
    (ap : 0<a) (gp : 0<g) (bp₀ : 0<B) (qp : 0<q) (qg : 1≤2*g*q)
    (u : first rev b (b*c)*g*κ₁=1) (v : last rev b (b*c)*a*κ₂=1)
    (q₁ : ∀ θ,Box k θ → Deck (2*n) (64*z) (U θ)) :
    ∃ W:(Nat → R) → R → R,∀ θ,Box k θ →
      Receipt rev b c a g B C₀ S₀ Y₀ (A.Y (U θ)) (T.Y (fun _ => 0)) (W θ) ∧
      Sample mode hc b c L₁ L₂ K (b*a*g) B (W θ) := by
  have q₀:=Deck.null (n:=2*n) (show 0≤64*z by have :=G₀.zp;grind)
  have zp:=mul_pos (mul_pos bp ap) gp
  have step (θ : Nat → R) : ∃ M:R → R,Box k θ →
      Receipt rev b c a g B C₀ S₀ Y₀ (A.Y (U θ)) (T.Y (fun _ => 0)) M ∧
      Sample mode hc b c L₁ L₂ K (b*a*g) B M := by
    by_cases hθ : Box k θ
    · have p₀:=q₁ θ hθ
      cases rev
      · obtain ⟨M,f,y⟩:=readout hc bp cp unit path id A T p₀ q₀ ap gp bp₀ qp qg u v
        exact ⟨M,fun _ => ⟨y,record hc bp cp unit kp zp B
          (A.seg _ p₀) (T.seg _ q₀) (A.member _ p₀) (T.member _ q₀) f⟩⟩
      obtain ⟨M,f,y⟩:=readReverse hc bp cp unit path id A T p₀ q₀ ap gp bp₀ qp qg u v
      exact ⟨M,fun _ => ⟨y,record hc bp cp unit kp zp B
        (T.seg _ q₀) (A.seg _ p₀) (T.member _ q₀) (A.member _ p₀) f⟩⟩
    exact ⟨fun _ => 0,fun h => False.elim (hθ h)⟩
  exact ⟨fun θ => Classical.choose (step θ),fun θ => Classical.choose_spec (step θ)⟩

theorem familyScalar (F₁ : EndArm G₀ κ₁ X B K e₀ mode)
    (coord : ∀ i,i<2*n → Scalar k (Box k) (fun θ => U θ i))
    (q₁ : ∀ θ,Box k θ → Deck (2*n) (64*z) (U θ))
    (v : ∀ θ,Box k θ →
      Receipt rev b c a g B C₀ S₀ Y₀ (F₁.Y (U θ)) A₂ (V₁ θ))
    (hr : 0<r) :
    Scalar k (Box k) (fun θ => costDifference (b*a*g) B (V₁ θ) r) := by
  have l:=F₁.scalar r (le_of_lt hr)
  have j:=via l coord q₁
  have p : Scalar k (Box k) (fun θ => Taper.poly
      (a*first rev (S₀ r 1) (vertical b c C₀ Y₀ r))
      (g*last rev (S₀ r 1) (vertical b c C₀ Y₀ r))
      (joint b c S₀ Y₀ r) (F₁.Y (U θ) r) (A₂ r)) :=
    (((Scalar.const _).mul j).add (Scalar.const _)).add
      (((Scalar.const _).mul j).mul (Scalar.const _))
  apply same (((Scalar.const (b*a*g*(C₀ r 1-1))).add p).sub (Scalar.const (B*r)))
  intro θ hθ
  have h:=(v θ hθ).clock r (le_of_lt hr)
  unfold costDifference
  grind (ematch := 0)

#print axioms samples
#print axioms familyScalar

end Precise
end Optical.Taper.Fixed


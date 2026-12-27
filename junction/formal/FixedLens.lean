import FixedLensModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

variable {κ : Kernel (1:R)} {σ : Kernel c} {C₀ S₀ X₀ Y₁ : R → R → R}
open Lattice Taper Taper.Boundary
variable {mode : Optical.Taper.Boundary.Design R}
variable {E : R → R} {e : R} {G₀ : Join.Grid E n e d s L δ}

variable {κ₁ κ₂ e₀ g : R}
/-- All-orders holomorphic correction for the weighted path.
    The first arm is always the active one, at the second attachment if
    rev is true. Each arm reports a load divided by its own scale. -/
theorem fixedDisk (hc : CompleteUnit R) (i : 0<b)
    (h : Short.Vol.Path b c κ σ C₀ S₀ X₀ Y₁) (u : ∀ x,Inside 1 x → κ.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₁ P₀ T₀ V₀ W₀)
    (A₁ : EndArm G₀ κ₁ X B K e₀ mode) (A₂ : EndArm G₀ κ₂ Y B K e₀ mode)
    (rev : Bool) (a₀ : 0≤a) (a₁ : a≤2) (g₀ : 0≤g) (g₁ : g≤2)
    (db : 32*d≤1) (r₀ : 1≤B) (bs : 80≤B*d^2)
    (q : Deck (2*n) (64*e) p) :
    ∃ F : Map R,
      (∀ u,4*mag u≤1 → (∀ j,Germ j F u) ∧ mag (F u)*2^(100*n)≤1) ∧
      (∀ y x r : R,4*mag (real y)≤1 → x*(d*(1-y))=1+y → B*r=x^2-1 → 0≤r →
        F (real y)=real (Taper.error y x
          (a*(if rev then c⁻¹*(V₀ r).v else (T₀ r).v))
          (g*(if rev then (T₀ r).v else c⁻¹*(V₀ r).v)) (b⁻¹*c⁻¹*(W₀ r).v)
          ((x-1)*(1+(1+y)*Taper.read p (2*n) y)) (A₁.Y p r) (A₂.Y (fun _ => 0) r))) := by
  have q₀ : Deck (2*n) (64*e) (fun _ => 0) := Deck.null (by have := G₀.zp;grind)
  have setup := G₀.setup
  have cost₀ := initialCost setup.clock (covered q (le_of_lt setup.dp) G₀.d1 G₀.hn G₀.zp)
  have tiny := G₀.tiny
  obtain ⟨S,T,A₀,path₀⟩ := Lens.path hc i h u m₀
  let F₁ := if rev then T else S
  let F₂ := if rev then S else T
  have h₁ : Factor F₁ := by
    unfold F₁; split
    · exact path₀.second
    exact path₀.first
  have h₂ : Factor F₂ := by
    unfold F₂; split
    · exact path₀.first
    exact path₀.second
  let s₁ := A₁.seg p q
  let s₂ := A₂.seg _ q₀
  obtain ⟨H₁,t₁⟩ := arm hc s₁.speed (le_of_lt s₁.len)
  obtain ⟨H₂,t₂⟩ := arm hc s₂.speed (le_of_lt s₂.len)
  have eps := reserveBound (R:=R) n G₀.hn
  have model : WideModel B d a g κ₁⁻¹ κ₂⁻¹ X Y (reserve n) (A₁.speed p)
      (A₂.speed (fun _ => 0)) (mask d p) (2*n+1) F₁ F₂ A₀ H₁ H₂ :=
    ⟨setup.dp,db,by grind,bs,eps.2.1,h₁,h₂,path₀.third,a₀,a₁,g₀,g₁,t₁,t₂,
      A₁.disk p q,(A₂.disk _ q₀).vanish (nullMask d (2*n)),by grind⟩
  refine ⟨wideError B d a g κ₁⁻¹ κ₂⁻¹ F₁ F₂ A₀ H₁ H₂ (mask d p) (2*n+1),?_,?_⟩
  · intro v hv
    have j := model.analytic hv
    exact ⟨j.1,le_trans (mul_le_mul_of_nonneg_right j.2
      (High.pow_nn (show (0:R)≤2 by grind) _)) eps.2.2⟩
  intro y x r hy hx hr l
  obtain ⟨p₁,p₂,p₃⟩ := path₀.agree r l
  have v₁ : F₁ (real r)=real (if rev then c⁻¹*(V₀ r).v else (T₀ r).v) := by
    unfold F₁; split
    · exact p₂
    exact p₁
  have v₂ : F₂ (real r)=real (if rev then (T₀ r).v else c⁻¹*(V₀ r).v) := by
    unfold F₂; split
    · exact p₁
    exact p₂
  have eq := model.agree (A₁.solver p q) (A₂.solver _ q₀) hy hx hr l v₁ v₂ p₃
  rw [A₁.Yeq q,A₂.Yeq q₀,eq,directMask q.1 d hx]

#print axioms fixedDisk
end Optical.Lens

import LensModel
import RegLeaf
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

variable {K₁ K₂ : R} {s₁ : Segment w₁ L₁ K₁} {s₂ : Segment w₂ L₂ K₂}

def Output (B d b c ε : R) (p : Nat → R) (m : Nat)
    (T V W : R → YLow.Jet R) (ρ₁ ρ₂ : R → R) (F : Map R) :=
  (∀ u,4*mag u≤1 → (∀ n,Germ n F u) ∧ mag (F u)≤256*ε) ∧
  ∀ (y x r : R),4*mag (real y)≤1 → x*(d*(1-y))=1+y → B*r=x^2-1 → 0≤r →
    let z := real x
    let s := real (T r).v
    let v := real (c⁻¹*(V r).v)
    let a := real (b⁻¹*c⁻¹*(W r).v)
    let h := real (r*ρ₁ r)
    let j := real (c*(r*ρ₂ r))
    let i := ideal p m (real y) z
    0<sqn (bottom (real y) z s a) ∧
    F (real y)*bottom (real y) z s a=chartValue s v a h j-chartValue s v a i (z-real 1)

theorem Arm.solve {t : Segment w L K} (a : Arm L w H₁) (o : Solver t) (i : 0≤r) :
    H₁ (real r)=real (r*o.model.rho r) := by
  obtain ⟨_,e,j,k,l⟩ := o.traces i
  rw [a.physical t.complete (le_of_lt t.len) i e j k,l]

theorem Model.output (a : Model B d b c L₁ L₂ ε w₁ w₂ p m T₀ V₀ W₀ S T A₀ H₁ H₂)
    (o : Solver s₁) (q : Solver s₂) :
    Output B d b c ε p m T₀ V₀ W₀ o.model.rho q.model.rho (error B d c S T A₀ H₁ H₂ p m) := by
  refine ⟨fun _ => a.analytic,?_⟩
  intro y x r i j k l
  have u := a.budget (region a.dp a.ds i)
  have e := freq_real i a.dp j
  have t := rate_real k a.bp
  obtain ⟨v,w,g⟩ := a.path.agree r l
  have z := a.first.solve o l
  have z₀ := a.second.solve q l
  have z₁ : real c*real (r*q.model.rho r)=real (c*(r*q.model.rho r)) := by
    apply Bridge.ext <;>simp <;>grind
  unfold error
  dsimp only
  rw [e,t,v,w,g,z,z₀,z₁] at u ⊢
  exact ⟨u.pos,u.identity⟩

variable {κ : Kernel (1:R)} {σ : Kernel c} {C₀ S₀ X₀ Y₁ : R → R → R}

theorem report (hc : CompleteUnit R) (i : 0<b)
    (h : Short.Vol.Path b c κ σ C₀ S₀ X₀ Y₁) (u : ∀ x,Inside 1 x → κ.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₁ P₀ T₀ V₀ W₀)
    (y : 0<d) (j : 32*d≤1) (v : 0<B) (r : 80≤B*d^2) (t : ε≤1)
    (o : Solver s₁) (q : Solver s₂)
    (low : Accuracy B d L₁ 1 ε w₁ p m)
    (high : Accuracy B d L₂ c ε w₂ (fun _ => 0) 0) (small : cost p m≤1) :
    ∃ F, Output B d b c ε p m T₀ V₀ W₀ o.model.rho q.model.rho F := by
  obtain ⟨S,T,A₀,b₀⟩ := path hc i h u m₀
  obtain ⟨H₁,a⟩ := arm hc s₁.speed (le_of_lt s₁.len)
  obtain ⟨H₂,e⟩ := arm hc s₂.speed (le_of_lt s₂.len)
  have z : Model B d b c L₁ L₂ ε w₁ w₂ p m T₀ V₀ W₀ S T A₀ H₁ H₂ :=
    ⟨y,j,v,r,t,b₀,a,e,low,high,small⟩
  exact ⟨_,z.output o q⟩
#print axioms report
end Optical.Lens

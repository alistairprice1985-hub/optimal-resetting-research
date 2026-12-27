import BoundaryStretch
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

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

open Lens Correct.Barrier DiskProof Short.Taylor
variable {P Q : R → Bridge.C R} {Z : Bridge.C R} {U : Map R} {ε : R}

theorem normalizedArm {s : Segment w X K} (o : Solver s) (i : 0<b) :
    ∃ U, Arm (b⁻¹*X) (physical b w) U ∧
      ∀ r, 0≤r → U (real r)=real (r*(b*o.model.rho r)) := by
  obtain ⟨U,a⟩:=arm s.complete s.speed (le_of_lt s.len)
  have m : b*(b⁻¹*X)=X:=by
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  refine ⟨fun z=>real b*U z,⟨fun z j n=>(Germ.const _).mul (a.regular z j n),?_⟩,?_⟩
  · intro z j
    obtain ⟨P,Q,v,p,q,e⟩:=a.normalized z j
    refine ⟨_,_,stretchIV s.complete v i m,?_,?_,?_⟩
    · rw [Semiring.mul_zero,p]
    · rw [m,q];apply Bridge.ext <;>simp <;>grind
    rw [Semiring.mul_zero,e];apply Bridge.ext <;>simp <;>grind
  intro r j
  dsimp only
  rw [a.solve o j]
  apply Bridge.ext <;>simp <;>grind

variable {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}
variable {K₁ K₂ : R} {s₁ : Segment w₁ L₁ K₁} {s₂ : Segment w₂ L₂ K₂}
variable {κ : Kernel (1:R)} {σ : Kernel c} {C₀ S₀ X₀ Y₁ : R → R → R}

theorem mountedReport (hc : CompleteUnit R) (i : 0<b)
    (h : Short.Vol.Path b c κ σ C₀ S₀ X₀ Y₁) (u : ∀ x,Inside 1 x → κ.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₁ P₀ T₀ V₀ W₀)
    (y : 0<d) (j : 32*d≤1) (v : 0<B) (r : 80≤B*d^2) (t : ε≤1)
    (o : Solver s₁) (q : Solver s₂)
    (low : Accuracy B d (b⁻¹*L₁) 1 ε (physical b w₁) p m)
    (high : Accuracy B d (b⁻¹*L₂) c ε (physical b w₂) (fun _ => 0) 0) (small : cost p m≤1) :
    ∃ F, Output B d b c ε p m T₀ V₀ W₀
      (fun r=>b*o.model.rho r) (fun r=>b*q.model.rho r) F := by
  obtain ⟨S,T,A₀,b₀⟩ := Lens.path hc i h u m₀
  obtain ⟨H₁,a,v₁⟩ := normalizedArm o i
  obtain ⟨H₂,e,v₂⟩ := normalizedArm q i
  have z : Lens.Model B d b c (b⁻¹*L₁) (b⁻¹*L₂) ε (physical b w₁)
      (physical b w₂) p m T₀ V₀ W₀ S T A₀ H₁ H₂ := ⟨y,j,v,r,t,b₀,a,e,low,high,small⟩
  refine ⟨Lens.error B d c S T A₀ H₁ H₂ p m,fun _=>z.analytic,?_⟩
  intro y' x r' i' j' k l
  have w:=z.budget (region z.dp z.ds i')
  have s:=freq_real i' z.dp j'
  have t':=rate_real k z.bp
  obtain ⟨p₁,p₂,p₃⟩:=z.path.agree r' l
  have m₁ : real c*real (r'*(b*q.model.rho r'))=real (c*(r'*(b*q.model.rho r'))) := by
    apply Bridge.ext <;>simp <;>grind
  unfold Lens.error
  dsimp only
  rw [s,t',p₁,p₂,p₃,v₁ r' l,v₂ r' l,m₁] at w ⊢
  exact ⟨w.pos,w.identity⟩

#print axioms mountedReport
end Boundary

end Optical.Taper

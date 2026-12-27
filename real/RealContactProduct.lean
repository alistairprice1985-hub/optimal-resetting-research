import PhysicalTable
import ContactValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace RealRestart.Contacts
open Optical.Taper Prism.JunctionLink Arbor Set Filter Topology
open scoped ContDiff
variable {K b c L₁ L₂ r t B x y z a d : ℝ} {f w v w₀ : ℝ→ℝ}
variable {j k n m:ℕ} {s:List ℝ}
set_option maxHeartbeats 1400000

theorem product (x:ℝ) (s:List ℝ) :
    ∃P:ℝ→ℝ,Continuous P ∧ 0<P x ∧ ∀r:ℝ,
      Depth.prod s r=(r-x)^(2*s.count x)*P r:=by
  induction s with
  | nil => exact ⟨fun _=>1,continuous_const,zero_lt_one,fun r=>by simp [Depth.prod]⟩
  | cons y s ih =>
    obtain ⟨P,h,p,e⟩:=ih
    by_cases j:y=x
    · subst y
      refine ⟨P,h,p,fun r=>?_⟩
      rw [Depth.prod,e,List.count_cons_self,Nat.mul_add,Nat.mul_one,pow_add]
      ring
    refine ⟨fun r=>(r-y)^2*P r,by fun_prop,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm j))) p,fun r=>?_⟩
    rw [Depth.prod,e]
    have u : (y::s).count x=s.count x:=by simp [j]
    rw [u]
    ring

def Power (f:ℝ→ℝ) (x:ℝ) (n:ℕ) :=
  ∃P Q:ℝ→ℝ,Continuous P ∧ Continuous Q ∧ 0<P x ∧
    ∀ᶠ r in 𝓝[>] x, (r-x)^n*P r≤f r-f x ∧ f r-f x≤(r-x)^n*Q r

theorem sandwich (pb:0<b) (u:0<B) (v:0<t) (_z:x∈s)
    (loc:a<x ∧ x<d) (atx:B=b*f x)
    (l:Depth.Control b B t a d s f) (h:Depth.Cap b B t a d s f):
    Power f x (2*s.count x):=by
  obtain ⟨P,H,J,e⟩:=product x s
  let A:=768*(32*t)^(2*s.length)
  let C:=8*B*t*(13+32*((2*s.length:ℕ):ℝ))
  have p:0<A:=by unfold A; positivity
  refine ⟨fun r=>B*t*P r/(A*b),fun r=>C*P r/(t^(2*s.length)*b),
    by fun_prop,by fun_prop,by dsimp;positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds loc.2)] with r hr hs
  have i:=l r (lt_trans loc.1 (mem_Ioi.mp hr)) hs
  have j:=h r (lt_trans loc.1 (mem_Ioi.mp hr)) hs
  rw [e] at i j
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (mul_pos p pb),le_div_iff₀ (by positivity)]
  unfold A C
  rw [atx] at *
  constructor <;> linarith only [i,j]

#print axioms sandwich

end RealRestart.Contacts

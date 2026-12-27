import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LocalExtr
import PhysicalPhi
import ShortExtreme

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Topology Filter Set
variable {f g h:ℝ→ℝ}

theorem ordinary (d : Moments.Der f g) (p : 0<x) : HasDerivAt f (g x) x:=by
  obtain ⟨a,pa,w,⟨B,pB,h⟩,e⟩:=d x p
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c pc
  refine Metric.eventually_nhds_iff.mpr ⟨min a (min 1 (c/B)),by positivity,?_⟩
  intro t ht
  rw [Real.dist_eq,sub_zero] at ht
  obtain ⟨l,u⟩:=abs_lt.mp (lt_min_iff.mp ht).1
  obtain ⟨v,b⟩:=lt_min_iff.mp (lt_min_iff.mp ht).2
  obtain ⟨i,j⟩:=abs_lt.mp v
  have m:=abs_le.mpr (h 0 t le_rfl zero_le_one i.le j.le)
  have n:=mul_le_mul_of_nonneg_left m (abs_nonneg t)
  have z : |t| * B<c:=(lt_div_iff₀ pB).mp b
  simp only [Real.norm_eq_abs,smul_eq_mul,e t l u]
  rw [show f x+t*(g x+t*w 0 t)-f x-t*g x=t*w 0 t*t by ring,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (n.trans z.le) (abs_nonneg t)

theorem short_at (d:Short.D f g) (p:0<x) : HasDerivAt f (g x) x:=by
  suffices h : Moments.Der f g from ordinary h p
  intro r l
  obtain ⟨a,i,w,b,m⟩:=d.jet r l.le
  refine ⟨min a r,lt_min i l,w,b,?_⟩
  intro z n u
  have q:=min_le_left a r
  have v:=min_le_right a r
  exact m z (by linarith) (by linarith) (by linarith)

theorem liftDerivative (l:∀x:ℝ,0<x → f x=g x) (p:0<x) (d:HasDerivAt g y x) :
    HasDerivAt f y x := by
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with t ht
  exact l t ht

theorem toWell (p:0≤x) (h:IsLocalMinOn f (Ici 0) x) : Short.Well f x:=by
  change ∀ᶠ y in 𝓝[Ici (0:ℝ)] x,f x≤f y at h
  obtain ⟨d,l,t⟩:=Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨p,d,l,?_⟩
  intro y py i j
  exact t (by rw [Real.dist_eq,abs_lt];constructor <;>linarith) py
#print axioms ordinary
#print axioms short_at
#print axioms toWell
end RealRestart

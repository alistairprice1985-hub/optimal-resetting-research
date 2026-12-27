import FixedRange
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}

def StrictAt (f:ℝ→ℝ) (r:ℝ):Prop :=
  0<r ∧ IsLocalMin f r ∧ deriv f r=0 ∧ ∀ᶠ s in 𝓝 r,s≠r → f r<f s

theorem strictFloor (hz:0<Z) (p:0<x) (m:r∈qs) (u:x<r) (v:r<y)
    (h:∀s,x<s → s<y → Floor Z B f s (s∈qs)) :
    StrictAt f r ∧ Z*f r=B:=by
  have a:=((h r u v).2.mpr m).symm
  have t:Ioo x y ∈ 𝓝 r:=Ioo_mem_nhds u v
  have l:IsLocalMin f r:=by
    apply Filter.eventually_of_mem t
    intro s i
    apply (mul_le_mul_iff_right₀ hz).mp
    rw [a]
    exact (h s i.1 i.2).1
  refine ⟨⟨p.trans u,l,l.deriv_eq_zero,?_⟩,a⟩
  let P: Set ℝ := {s | s∈qs ∧ s≠r}
  have d:P.Finite:=(List.finite_toSet qs).subset (fun _ j=>j.1)
  have z:Pᶜ ∈ 𝓝 r:=d.isClosed.isOpen_compl.mem_nhds (fun j=>j.2 rfl)
  apply Filter.eventually_of_mem (inter_mem t z)
  intro s i j
  have g:=h s i.1.1 i.1.2
  apply (mul_lt_mul_iff_right₀ hz).mp
  rw [a]
  exact lt_of_le_of_ne g.1 (fun e=>i.2 ⟨g.2.mp e,j⟩)

#print axioms strictFloor

end Junction
end RealRestart

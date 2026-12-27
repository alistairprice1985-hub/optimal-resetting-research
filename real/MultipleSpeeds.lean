import ConstantSpeed
import Twin

namespace RealRestart
open Prism.JunctionLink Arbor

/-- Two strictly positive global minima with a stationary point strictly
above both in between. The endpoint is strictly suboptimal. Both reflecting
densities are constant, and the whole path has unit speed. -/
theorem twoPositive :
    ∃ b L : ℝ, b+b=1 ∧ 17≤100*(4*L) ∧ 4*L≤1 ∧
    ∃ m : Medium (fun _ => 1) (fun _ => (100000000:ℝ)^2) (fun _ => (200000000:ℝ)^2)
         b b (10*L) L ((200000000:ℝ)^2),
    ∃ f : ℝ → ℝ, Result m complete f ∧ Twin.Meet f ∧
      ∃ g : ℝ → ℝ, Short.D f g ∧ ∃ x z y,
        0<x ∧ x<z ∧ z<y ∧ g x=0 ∧ g z=0 ∧ g y=0 ∧ Global f x ∧ Global f y ∧
        f x<f 0 ∧ f x<f z ∧ ∀ t, x≤t → t≤y → f t≤f z := by
  obtain ⟨b,p,h,k,f,⟨L,rfl,m,v⟩,s,w⟩:=Twin.coexist complete
  exact ⟨b,L,h,k.1,k.2,m,f,v,s,w⟩

#print axioms twoPositive
end RealRestart

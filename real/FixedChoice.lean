import FixedFar
import FixedBuild

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed

theorem offer (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    Offer b c K L₁ L₂:=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  exact fullOffer (build ℝ) kp bp cp unit l r

/-- A common interval, a common level and arbitrary placement for all
nonempty sublists up to the stated size. -/
def Menu (b c K L₁ L₂:ℝ) (m:ℕ):=
  ∃ x y Z B, 0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
    ∀ qs : List ℝ,1≤qs.length → qs.length≤m → (∀ r∈qs,x<r ∧ r<y) →
      ∀ mode : Boundary.Design ℝ, Fixed.Exact mode complete b c L₁ L₂ K Z B qs

theorem menu (p:RangeAt b c K L₁ L₂ m) : Menu b c K L₁ L₂ m:=by
  obtain ⟨x,y,Z,B,px,xy,pz,pb,g,h⟩:=p
  refine ⟨x,y,Z,B,px,xy,pz,pb,g,?_⟩
  intro qs q u v mode
  cases qs with
  | nil => simp at q
  | cons a l =>
    let qs:=a::l
    let ext:=qs++List.replicate (m-qs.length) a
    have len:ext.length=m:=by
      change qs.length≤m at u
      simp only [ext,List.length_append,List.length_replicate]
      omega
    have eq (r:ℝ):r∈ext ↔ r∈qs:=by
      simp only [ext,List.mem_append,List.mem_replicate]
      constructor
      · rintro (i|⟨_,rfl⟩)
        · exact i
        simp [qs]
      exact Or.inl
    obtain ⟨w,z,P,Q,j,R,S⟩:=h ext len (fun r t=>v r ((eq r).mp t)) mode
    exact ⟨w,z,P,Q,j,fun r=>(R r).trans (eq r),fun r p=>
      ⟨(S r p).1,(S r p).2.trans (eq r)⟩⟩

#print axioms offer
#print axioms menu

end Junction
end RealRestart

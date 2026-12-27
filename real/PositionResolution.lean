import PositionClasses
import PositionBargain
import PositionShift
import PositionCapFrame

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

/-- All positive resolutions with barrier at most two. -/
theorem lower (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1) :
    ∃k:ℕ,1≤k ∧ Smooth K b c L₁ L₂ (1+ε) k ∧
      (limitingWeight b c L₁ L₂)^64*resolutionScale (fixedScale K b c L₁ L₂) ε≤10^93*k:=by
  have xp:=(lowerOne kp bp cp l.le r.le).1
  obtain ⟨zp,a,h⟩:=weight bp cp unit L₁ L₂
  have zu:=a.trans h
  rcases le_total (1-Real.log ε) (12000*(1+Real.log (1+PositionCap.budget K b c L₁ L₂)))
    with trim|fine
  · obtain ⟨k,i,g,v⟩:=mid kp bp cp unit l r ep em trim
    have f:=reduceBudget xp zp zu (slope kp bp cp unit l r) ep em
    exact ⟨k,i,g,by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩
  rcases PositionCap.frame kp bp cp unit l r with s|⟨n,j,⟨m,jm⟩,u,w,rev,fr⟩
  · refine ⟨1,le_rfl,one kp bp cp unit l r _,?_⟩
    have t:resolutionScale (fixedScale K b c L₁ L₂) ε≤fixedScale K b c L₁ L₂:=
      min_le_left _ _
    rw [Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left t (pow_nonneg zp.le 64)]
  have v:4000*(1+Real.log (n:ℝ))≤1-Real.log ε:=by linarith
  obtain ⟨k,i,x,g⟩:=frameFine fr j ⟨m,by omega⟩ kp bp cp unit ep em v
  have np:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have t:=liftBound (zero_lt_one.trans_le xp) np zp zu u ep em
  exact ⟨k,i,see g,by linarith⟩

/-- The fixed-position precision law. Both bounds are uniform when
the start and the junction approach one another with min L₁ L₂ ≤ b ≤ 1/2.
For every other fixed interior position the dependence is explicit. -/
theorem prescribedSmall (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1)
    {F:ℕ→Prop} (a:Classes K b c L₁ L₂ (1+ε) F) :
    ∃n:ℕ,Largest F n ∧ 1≤n ∧
      (limitingWeight b c L₁ L₂)^64*resolutionScale (fixedScale K b c L₁ L₂) ε≤10^93*n ∧
      (n:ℝ)≤10^29*resolutionScale (fixedScale K b c L₁ L₂) ε:=by
  apply conclude a (lower kp bp cp unit l r ep em) (by norm_num)
  rintro m ⟨_,_,d,e,_,_,_,g,s⟩
  exact PositionCap.upper g bp d e ep em s
#print axioms prescribedSmall
#print axioms prescribedLarge

end RealRestart.Spacing.PositionBase

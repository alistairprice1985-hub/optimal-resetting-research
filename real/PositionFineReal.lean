import PositionFine
import FineMaximum

/-! The very fine barrier lower bound for the real fixed-position model. -/
noncomputable section
namespace RealRestart.Spacing
open Optical.Taper Optical.Taper.Fixed Optical.Taper.Fine
open Arbor Prism.JunctionLink Short.RI Short.Vol
set_option maxHeartbeats 1600000
variable {b c K L₁ L₂ ε q : ℝ} {n k : ℕ} {rev : Bool}

theorem frameLengths (fr : Frame Switches.Brownian.exp rev n b c L₁ L₂ K) :
    0<L₁ ∧ 0<L₂ := by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  obtain ⟨a,g,e₀,H,s₀,D,d₀,t,h,B₀,d,s,B,L,κ₁,κ₂,q,o,_,_,_,_,km,kn,_,_,
    room,away,_,_⟩:=fr.data
  have h : 1≤Switches.Brownian.exp (2*s) := by
    linarith only [Switches.Brownian.exponential.lower (2*s),o.sp]
  have l : 0<first rev L₁ L₂ :=
    pos_of_mul_pos_right (by linarith only [room,h,o.ep] : 0<κ₁*first rev L₁ L₂)
      (by linarith only [km])
  have r : 0<last rev L₁ L₂ :=
    pos_of_mul_pos_right (by linarith only [away,h,o.ep] : 0<κ₂*last rev L₁ L₂)
      (by linarith only [kn])
  cases rev
  · exact ⟨l,r⟩
  exact ⟨r,l⟩

theorem flatVisible (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1)
    (l : 0<L₁) (r : 0<L₂) (q : ℝ) :
    Visible smoothForm complete b c L₁ L₂ K 1 q := by
  let g : Medium flat flat flat b c L₁ L₂ K :=
    ⟨⟨uniform ℝ,⟨regularC 1,fun _ _=>le_rfl⟩,regularC 1,fun _ _=>le_rfl⟩,
      ⟨fun _ _=>kp,fun _ _=>kp,fun _ _=>kp⟩,bp.le,cp,unit,l.le,r.le⟩
  have p : smoothForm.accepts flat := by
    refine ⟨1,flat,zero_lt_one,Bern.Polynomial.const 1,?_⟩
    funext x
    simp [Boundary.cut,Optical.Taper.flat]
  obtain ⟨x,h⟩:=(Prism.JunctionLink.canonical complete g).attained
  refine ⟨flat,flat,p,p,g,fun _ => x,fun _ _ => h,?_⟩
  intro i j u v
  omega

/-- At a resolution finer than the power threshold in the frame size,
at least a constant multiple of the full counting law is visible.
Small frames use a constant unit-density witness at this same junction. -/
theorem frameFine (fr : Frame Switches.Brownian.exp rev n b c L₁ L₂ K)
    (hn : 2≤n) (even : ∃ m,n=2*m)
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1)
    (ep : 0<ε) (em : ε≤1) (fine : 4000*(1+Real.log (n:ℝ))≤1-Real.log ε) :
    ∃ k:ℕ, 1≤k ∧ resolutionScale (n:ℝ) ε ≤ 10^29*(k:ℝ) ∧
      Visible smoothForm complete b c L₁ L₂ K k (1+ε) := by
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [resolutionScale_eq np ep em]
  by_cases cap : (10:ℝ)^15 ≤ n
  · have m : (n:ℝ)≤10^23*(n:ℝ) := by linarith only [np]
    obtain ⟨k,p,i,z,w,u,nodes⟩:=layout cap le_rfl m ep fine
    letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
    obtain ⟨f,g,v,r,md,a⟩:=frameVisible complete Switches.Brownian.exponential
      cp unit kp fr u nodes even smoothForm
    exact ⟨k,i,z,f,g,v,r,md,relax (Prism.JunctionLink.canonical complete md) a
      (by linarith only [w])⟩
  obtain ⟨l,r⟩:=frameLengths fr
  refine ⟨1,le_rfl,?_,flatVisible kp bp cp unit l r _⟩
  unfold law
  apply (min_le_left _ _).trans
  rw [Nat.cast_one]
  linarith only [cap]

#print axioms frameFine
end RealRestart.Spacing


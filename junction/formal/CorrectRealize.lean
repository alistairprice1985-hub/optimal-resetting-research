import CorrectReference
import CorrectPositive
import CorrectNumbers
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol Tip
namespace Reference
theorem existence (hc : CompleteUnit R) {ξ δ L:R} (xp:0<ξ)(sq:ξ^2=2)(dp:0<δ)(lp:0<L)
    (endpt:Bool)(cut : if endpt then 64*ξ<10935*δ^4 else 16*ξ<3645*δ^4) :
    ∃ h:R,0<h ∧ ∀ e K:R,0<e → e<h → 1≤K → K*e^8=1 → Realized e K L δ endpt := by
  obtain ⟨b,y⟩ := divide (show (0:R)<2 by grind) 1
  have bp : 0<b := by grind
  have bb : b+b=1 := by grind
  let d : Density 1 (fun _ => (1:R)) := ⟨Short.RI.regularC 1,fun _ _ => le_refl _⟩
  obtain ⟨N,S,O,T,P,F,Y,U,p,z⟩ := regPath hc d (le_of_lt bp) bp bb
  obtain ⟨W,A,lens,α,a2,ym,yd⟩ := centered hc p z
  obtain ⟨X,xi⟩ := divide (show (0:R)<12 by grind) ξ
  have xp0:0<X := by grind
  have a0 : 6*X^2=A 1 := by have e : (12*X)^2=2 := by rw [xi,sq]
                            grind
  obtain ⟨H,s⟩ := divide (show (0:R)<8 by grind) (3*δ)
  obtain ⟨Q,r⟩ := divide (show (0:R)<45 by grind) ((3*X)^4+45*(A 1)^2)
  have q : 45*(Q-(A 1)^2)=(3*X)^4 := by grind
  apply Classical.byContradiction
  intro no
  have smaller (h:R) (hp:0<h) : ∃ t: Tip R, t.e<h ∧ (6*t.x^2=A 1+H*t.e ∧ ¬Realized t.e t.K L δ endpt) := by
    apply Classical.byContradiction
    intro neg
    apply no
    refine ⟨h,hp,?_⟩
    intro e K ep eh kp ke
    obtain ⟨t,i,j,g⟩:=create hc ep kp ke (α:=A 1) (H:=H) (by grind) (by grind)
    apply Classical.byContradiction
    intro hy
    exact neg ⟨t, by rw [i];exact eh,g,by rw [i,j];exact hy⟩
  obtain ⟨u,el,bad⟩:=tipSequence hc _ smaller
  let j : Race u := ⟨b,b,1,P,Y,F,U,W,A,H,X,Q,by grind,lens,el,xp0,a0,fun i => (bad i).1,q⟩
  have cs:=constants y yd α a2 sq xi q
  have cd:6*j.D=1:=by
    change 6*(Raw.unit b b*((Y 0).d-A 1*(Y 0).v))=1
    rw [ym]
    exact cs.1
  have bounds := numbers xp cd (show 320*j.g=1 from cs.2.1) (show ξ*j.B=16 from cs.2.2) s
  have small : Late (fun i => (u i).L<L) := by
    have h := (Lim.const 4).mul (((el.mul el).mul (el.mul el)).mul j.s.converges.1)
    apply (h.up (show 4*((0*0*(0*0))*j.X)<L by grind)).imp
    intro i k
    rw [(u i).cut,(u i).ax]
    grind
  cases endpt with
  | false =>
    obtain ⟨i,ls,w,a,r,g,_,pos,tie⟩ := (small.and (j.positiveTie lp (bounds.1 (by simpa using cut)))).one
    exact (bad i).2 (obtainTree hc bp bb p z (u i) w g ls (length (u i) α s (bad i).1) tie (by simpa using pos))
  | true =>
    obtain ⟨i,ls,w,r,g,tie⟩ := (small.and (j.zeroTie lp (bounds.2 (by simpa using cut)))).one
    exact (bad i).2 (obtainTree hc bp bb p z (u i) w g ls (length (u i) α s (bad i).1) tie (by simp))
#print axioms existence
#print axioms Correct.uniformLower
end Reference
end Correct

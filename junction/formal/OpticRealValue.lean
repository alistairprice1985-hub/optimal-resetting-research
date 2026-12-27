import OpticRespCart
import OpticConstant
import OpticInstall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
variable {E : R → R} {K μ : R} {js : List (Tile R)}
theorem Installed.responseEq (p0 : Installed p n d y t k B X K js)
    (sol : Solver p0.arm) (hr : 0≤r) (e : Switch.BM.Exponential E)
    (m : y=E (-2*s)) (h : 0≤s) (l : 1≤x) (eq : r*B=x^2-1)
    (j : 0≤μ) (sq : μ^2=1024*(x^2-1)) :
    let H := terminalValue E μ (X-coreWidth p n d y t k)
    0≤H ∧ real (r*sol.model.rho r)=response p n d y k (real x) (real (E (-2*s*x))) (real H) := by
  intro H
  obtain ⟨q⟩ := solverExists p0.tail
  obtain ⟨F,i1,i2,i3,i4⟩ := sol.traces hr
  obtain ⟨G,j1,j2,j3,_⟩ := q.traces hr
  have T : Trace (fun _ => B*1024) (X-width js) K r (q.f r).val G :=
    ⟨p0.tail,hr,j1,j2,j3⟩
  have hx : -G 0=H := by
    unfold H;rw [←p0.widthEq]
    apply terminalEq T e j
    intro _ _ _;grind
  have t0 : 0≤H := by have := T.neg (x:=0) ⟨le_refl _,le_of_lt p0.tail.len⟩;grind
  have a : width js+(X-width js)=X := by grind
  have d0 := Delay.exp e (s:=2*s) (by grind) l
  rw [show -(2*s)= -2*s by grind] at d0
  have d1 : mag (real (E (-2*s*x)))≤1 := by rw [magReal d0.xp];exact le_trans d0.order d0.yp
  obtain ⟨U,z⟩ := p0.fitted.realSignal (f:=(sol.f r).val) (g:=F)
    p0.certificate.clock (by rw [a];exact i1) (by rw [a];exact i3) T (fun _ _ _ => rfl) e m (by grind) eq
  rw [i2,i4,hx] at z
  have xp : 0<(real x).re := by rw [realRe];grind
  have u : 0≤dot (real x) (real H) := by
    unfold dot;simp only [realRe,realIm];have := mul_nonneg (show 0≤x by grind) t0;grind
  exact ⟨t0,p0.certificate.structureOK.transfer p0.plan p0.arm.complete z (le_of_lt xp) d1
    (p0.plan.passive xp u k)⟩
#print axioms Installed.responseEq
end Optical

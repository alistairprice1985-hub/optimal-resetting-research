import SwitchBMBinary
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}


theorem Pair.comm (a : Pair F) : dx (ds F)=ds (dx F) := by
  induction a with
  | @row u v =>
    have h (f : R → R) : dx (fun _ s => f s)=(fun _ _ => 0) := by
      funext x s; exact congrFun (derEq (Diff.const _)) _
    change dx (fun _ s => der u s)=_
    rw [h,h]; funext x; exact (derEq (Diff.const _)).symm
  | @col u v =>
    have h (f : R → R) : ds (fun x _ => f x)=(fun _ _ => 0) := by
      funext x; exact derEq (Diff.const _)
    change _=ds (fun x _ => der u x)
    rw [h,h]; funext x s; exact congrFun (derEq (Diff.const _)) _
  | @heat E v =>
    have h : der (fun x : R => -x)=(fun _ => -1) := by
      apply derEq
      rw [show (fun x : R => -x)=(fun x => 0-x) by funext; grind]
      exact ((Diff.const 0).sub Diff.id).eq (by intros; grind)
    rw [dHeat v,xHeat v,(Pair.col Nice.id.neg).xMul (Pair.heat v),
      (Pair.row Nice.id.neg).dMul (Pair.heat v),xHeat v,dHeat v]
    funext x s; unfold dx ds; rw [h]; grind
  | add h k a b => rw [h.dAdd k,h.xAdd k,h.d.xAdd k.d,h.spatial.dAdd k.spatial,a,b]
  | sub h k a b => rw [h.dSub k,h.xSub k,h.d.xSub k.d,h.spatial.dSub k.spatial,a,b]
  | mul h k a b =>
    rw [h.dMul k,h.xMul k,(h.d.mul k).xAdd (h.mul k.d),
      (h.spatial.mul k).dAdd (h.mul k.spatial),h.d.xMul k,h.xMul k.d,h.spatial.dMul k,h.dMul k.spatial,a,b]
    funext; grind

noncomputable def liftOp (ws : List (R → R)) (F : R → R → R) :=
  fun x => run ws (F x)

theorem Pair.wrPair (p : Pair F) (h : Nice u) : Pair (fun x => wr u (F x)) :=
  ((Pair.row h).mul p.d).sub ((Pair.row h.d).mul p)

theorem Pair.wrComm (p : Pair F) (h : Nice u) :
    dx (fun x => wr u (F x))=(fun x => wr u (dx F x)) := by
  change dx (fun x s => u s*ds F x s-der u s*F x s)=_
  rw [((Pair.row h).mul p.d).xSub ((Pair.row h.d).mul p),
      (Pair.row h).xMul p.d,(Pair.row h.d).xMul p,p.comm]
  have e (f : R → R) : dx (fun _ s => f s)=(fun _ _ => 0) := by
    funext x s; exact congrFun (derEq (Diff.const _)) _
  rw [e,e]
  funext x s; unfold wr ds; grind

theorem Pair.runPair (p : Pair F) (h : Good ws) : Pair (liftOp ws F) := by
  induction ws generalizing F with
  | nil => exact p
  | cons u ws ih => exact ih (p.wrPair h.head) h.tail

theorem Pair.runComm (p : Pair F) (h : Good ws) :
    dx (liftOp ws F)=liftOp ws (dx F) := by
  induction ws generalizing F with
  | nil => rfl
  | cons u ws ih =>
    change dx (liftOp ws (fun x => wr u (F x)))=_
    rw [ih (p.wrPair h.head) h.tail,p.wrComm h.head]
    rfl

theorem Pair.runDiff (p : Pair F) (h : Good ws) (s : R) :
    Diff (fun x => run ws (F x) s) (fun x => run ws (dx F x) s) := by
  have a := ((p.runPair h).first s).diff
  have b : der (fun x => liftOp ws F x s)=(fun x => liftOp ws (dx F) x s) :=
    funext (fun x => congrFun (congrFun (p.runComm h) x) s)
  rw [b] at a; exact a

#print axioms Pair.runDiff
end Switch.BM

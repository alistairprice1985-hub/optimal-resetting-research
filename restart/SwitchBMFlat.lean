import SwitchBMRate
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
open FirstStep
variable {μ ν : List (R × R)}


theorem secondAt (hc : CompleteUnit R) (nf : Nice f) (l : 0<t) (h : f t=0) (z : der f t=0)
    (v : ∀ x,0<x → 0≤f x) :
    0≤der (der f) t ∧ (der (der f) t=0 → der (der (der f)) t=0) := by
  have right (δ : R) (p : 0<δ) : ∃ x,t<x ∧ x<t+δ ∧ 0≤der (der f) x := by
    obtain ⟨y,a,b,j⟩ := meanValue hc (show t<t+δ by grind) nf
    have r : 0≤der f y := by
      apply (mul_le_mul_iff_of_pos_right p).mp
      have := v (t+δ) (by grind); grind
    obtain ⟨x,g,k,d⟩ := meanValue hc a nf.d
    exact ⟨x,g,by grind,by apply (mul_le_mul_iff_of_pos_right (show 0<y-t by grind)).mp; grind⟩
  have left (δ : R) (p : 0<δ) : ∃ x,t-δ<x ∧ x<t ∧ 0≤der (der f) x := by
    obtain ⟨u,g,i,w⟩ := smaller p l
    obtain ⟨y,a,b,j⟩ := meanValue hc (show t-u<t by grind) nf
    have r : der f y≤0 := by
      apply (mul_le_mul_iff_of_pos_right g).mp
      have := v (t-u) (by grind); grind
    obtain ⟨x,c,k,d⟩ := meanValue hc b nf.d
    exact ⟨x,by grind,k,by apply (mul_le_mul_iff_of_pos_right (show 0<t-y by grind)).mp; grind⟩
  constructor
  · by_cases k : 0≤der (der f) t
    · exact k
    obtain ⟨δ,p,y⟩ := nf.d.d.neg.sign (x:=t) (by grind)
    obtain ⟨x,a,b,j⟩ := right δ p
    have := y x (by grind) b; grind
  intro k
  by_cases m : 0<der (der (der f)) t
  · obtain ⟨δ,p,y⟩ := nf.d.d.d.sign m
    obtain ⟨x,a,b,j⟩ := left δ p
    obtain ⟨s,r,q,u⟩ := meanValue hc b nf.d.d
    have := mul_pos (y s (by grind) (by grind)) (show 0<t-x by grind); grind
  by_cases w : der (der (der f)) t=0
  · exact w
  obtain ⟨δ,p,y⟩ := nf.d.d.d.neg.sign (x:=t) (by grind)
  obtain ⟨x,a,b,j⟩ := right δ p
  obtain ⟨s,r,q,u⟩ := meanValue hc a nf.d.d
  have := mul_pos (y s (by grind) (by grind)) (show 0<x-t by grind); grind

theorem Nice.dWr (n : Nice f) (m : Nice g) :
    der (wr f g)=(fun x => f x*der (der g) x-der (der f) x*g x) := by
  unfold wr
  rw [(n.mul m.d).dSub (n.d.mul m),n.dMul m.d,n.d.dMul m]
  funext; grind

theorem flatTransfer (n : Nice f) (l : 0<t)
    (h : gap f a b t=0) (z : der (gap f a b) t=0)
    (u : der (der (gap f a b)) t=0) (v : der (der (der (gap f a b))) t=0) :
    wr (sq f) (peak f) t=0 ∧ der (wr (sq f) (peak f)) t=0 := by
  have d := n.gapN a b
  have m := n.midN b
  have q : wr f (gap f a b)=(fun x => x*mid f b x) := funext (n.first _ _)
  have t0 : t≠0 := by grind
  have e : mid f b t=0 := by
    have r := congrFun q t
    unfold wr at r; grind
  have j : der (mid f b) t=0 := by
    have r := congrFun (congrArg der q) t
    rw [n.dWr d,Nice.id.dMul m,derEq Diff.id] at r; grind
  have k : der (der (mid f b)) t=0 := by
    have r := congrFun (congrArg der (congrArg der q)) t
    rw [n.dWr d,Nice.id.dMul m,derEq Diff.id,
      (n.mul d.d.d).dSub (n.d.d.mul d),n.dMul d.d.d,n.d.d.dMul d,
      ((Nice.const 1).mul m).dAdd (Nice.id.mul m.d),
      (Nice.const 1).dMul m,Nice.id.dMul m.d,derEq Diff.id] at r
    grind
  have y : wr (sq f) (mid f b) t=0 := by unfold wr; rw [e,j]; grind
  have w : der (wr (sq f) (mid f b)) t=0 := by rw [n.sqN.dWr m]; grind
  have a0 : wr (sq f) (peak f)=(fun x => x*x*wr (sq f) (mid f b) x) :=
    funext (n.second b)
  rw [a0,(Nice.id.mul .id).dMul (n.sqN.wrN m)]
  grind

#print axioms flatTransfer
end Switch.BM

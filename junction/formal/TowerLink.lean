import TowerInverse
import TowerFactor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Link (E N : R → R) where
  w : R → R
  dw : R → R
  g : R → R
  dg : R → R
  wd : Der w dw
  gd : Der g dg
  pos : ∀ x,0<x → 0<w x
  up : ∀ x,0<x → 0≤dw x
  eq : ∀ x,0<x → g x=w x*E x
  slope : ∀ x,0<x → dg x=w x*N x
namespace Link
variable {E N : R → R} {a b B : R} {n : Nat}
theorem rolle (h : Link E N) (hc : CompleteUnit R) (p : 0<a) (l : a<b)
    (i : E a=0) (j : E b=0) : ∃ x,a<x ∧ x<b ∧ N x=0 := by
  obtain ⟨x,t,u,z⟩ := h.gd.rolle hc p l (by rw [h.eq a p,i];grind)
    (by rw [h.eq b (by grind),j];grind)
  have q : 0<x := by grind
  exact ⟨x,t,u,inject (h.pos x q) (by rw [←h.slope x q,z];grind)⟩
theorem compare (h : Link E N) (hc : CompleteUnit R) (p : 0<a) (l : a≤b)
    (i : E a=0) (bn : 0≤B) (bound : ∀ x,a≤x → x≤b → fac n*N x≤B*x^n) :
    fac (n+1)*E b≤B*b^(n+1) := by
  let M := (Der.const B).mul (h.wd.mul (power n))
  have m := ((Der.const (fac (n+1))).mul h.gd).sub M
  have z : ∀ x,a<x → x<b →
    0*h.g x+fac (n+1)*h.dg x-
    (0*(h.w x*x^(n+1))+B*(h.dw x*x^(n+1)+h.w x*(((n+1:Nat):R)*x^n)))≤0 := by
    intro x t u
    have xp : 0<x := by grind
    have j := mul_le_mul_of_nonneg_left (bound x (le_of_lt t) (le_of_lt u))
      (le_of_lt (mul_pos (cast_pos (R:=R) n) (h.pos x xp)))
    have v := mul_nonneg bn (mul_nonneg (h.up x xp) (le_of_lt (power_pos xp (n+1))))
    rw [fac,h.slope x xp]
    grind
  have v := m.decreases hc p l z
  rw [h.eq a p,i,h.eq b (by grind)] at v
  have j := mul_nonneg bn (le_of_lt (mul_pos (h.pos a p) (power_pos p (n+1))))
  exact cancel (h.pos b (by grind)) (by grind)
def minus (h : Link E N) : Link (fun x => -E x) (fun x => -N x) :=
  ⟨h.w,h.dw,fun x => 0-h.g x,fun x => 0-h.dg x,h.wd,(Der.const 0).sub h.gd,h.pos,h.up,
    by intro x p;dsimp only;rw [h.eq x p];grind,by intro x p;dsimp only;rw [h.slope x p];grind⟩
#print axioms compare
end Link
end Tower

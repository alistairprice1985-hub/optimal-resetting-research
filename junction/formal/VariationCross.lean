import VariationSmooth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
structure Cross (X Y : Nat→R→R) (i : Nat) : Prop where
  next : ∀ x,0<x → 0≤osc X Y i x → 0<osc X Y (i+1) x
  later : ∀ x y,0<x → x<y → 0≤osc X Y i x → 0<osc X Y i y

theorem Smooth.positive (p : Smooth X Y) (hc : CompleteUnit R)
    (i : Nat) (l : 0≤x) (j : x<y) (u : ∀ t,x<t → t<y → 0<osc X Y (i+1) t) :
    osc X Y i x<osc X Y i y := by
  apply (p.rate i).strict hc l j
  intro t k v
  exact mul_pos (p.grow _ (by grind)) (u _ k v)

theorem Smooth.negative (p : Smooth X Y) (hc : CompleteUnit R)
    (i : Nat) (l : 0≤x) (j : x<y) (u : ∀ t,x<t → t<y → osc X Y (i+1) t<0) :
    osc X Y i y<osc X Y i x := by
  have h := ((D.const 0).sub (p.rate i)).strict hc l j (by
    intro t k v
    have := mul_neg_of_pos_of_neg (p.grow i (x:=t) (by grind)) (u _ k v)
    grind)
  grind

theorem Smooth.lift (p : Smooth X Y) (hc : CompleteUnit R)
    (w : Cross X Y (i+1)) (z : osc X Y i 0≤0) : Cross X Y i := by
  have n (x : R) (h : 0<x) (l : 0≤osc X Y i x) : 0<osc X Y (i+1) x := by
    apply Classical.byContradiction
    intro bad
    have a := p.negative hc i (le_refl _) h (by
      intro t k v
      by_cases s : 0≤osc X Y (i+1) t
      · exact False.elim (bad (w.later t x k v s))
      grind)
    grind
  refine ⟨n,?_⟩
  intro x y l k r
  exact lt_of_le_of_lt r (p.positive hc i (le_of_lt l) k
    (fun t a _=>w.later x t l a (le_of_lt (n _ l r))))

theorem Cross.left (u : Cross X Y i) (t : x<y) (l : 0<x) (h : osc X Y i y≤0) :
    osc X Y i x<0 := by
  by_cases e : 0≤osc X Y i x
  · have := u.later x y l t e;grind
  grind

theorem roots (p : Smooth X Y) (hc : CompleteUnit R) (u : Cross X Y 1) (l : 0<x)
    (j : x<y) (a : osc X Y 0 x=0) (b : osc X Y 0 y=0) :
    osc X Y 1 x < 0 ∧ 0<osc X Y 1 y := by
  obtain ⟨t,i,k,e⟩ := (p.rate 0).rolle hc (le_of_lt l) j (a.trans b.symm)
  have g := p.grow 0 (x:=t) (by grind)
  have z : osc X Y 1 t=0 := by
    have q := congrArg (fun v=>(gain Y 0 t)⁻¹*v) e
    have := Field.inv_mul_cancel (show gain Y 0 t≠0 by grind)
    change gain Y 0 t*osc X Y 1 t=0 at e
    grind
  exact ⟨u.left i l (by grind),u.later _ _ (lt_trans l i) k (by grind)⟩
end Variation

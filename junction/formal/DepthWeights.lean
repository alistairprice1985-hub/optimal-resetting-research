import DepthRate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}
namespace Depth
variable {qs : List R}

def prod : List R → R → R
  | [],_ => 1
  | q::qs,r => (r-q)^2*prod qs r

theorem prodNN (qs : List R) (r : R) : 0≤prod qs r := by
  induction qs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg sq_nonneg ih

theorem prodPos (h : r∉qs) : 0<prod qs r := by
  induction qs with
  | nil => exact zero_lt_one
  | cons x xs ih =>
    simp only [List.mem_cons,_root_.not_or] at h
    have v : 0<(r-x)^2:=by
      rcases (show x≤r ∨ r≤x from le_total) with a|a
      · have :=mul_pos (show 0<r-x by grind) (show 0<r-x by grind);grind
      have :=mul_pos (show 0<x-r by grind) (show 0<x-r by grind);grind
    exact mul_pos v (ih h.2)

theorem headPair (p : PairedList f (x::qs) τ) :
    f (τ 0)=x ∧ τ 0=drop τ 0 ∧ PairedList f qs (drop (drop τ)) := by
  have u:=p 0 (by simp)
  refine ⟨u.1,u.2,?_⟩
  intro j i
  have q:=p (j+1) (by simp [i])
  rw [show 2*(j+1)=2*j+1+1 by omega,List.getElem_cons_succ] at q
  exact q

theorem compare (i : 0<t) (z : patch y) (w : PairedList (rate t d) qs τ)
    (m : ∀ j,j<2*qs.length → patch (τ j)) :
    prod qs (rate t d y)≤(32*t)^(2*qs.length)*chain τ (2*qs.length) y := by
  induction qs generalizing τ with
  | nil=>simp only [prod,List.length_nil,Nat.mul_zero,chain,Semiring.pow_zero,Semiring.one_mul];exact le_refl _
  | cons x xs ih =>
    obtain ⟨a,b,l⟩:=headPair w
    have u:=squarePrice i d (m 0 (by simp)) z
    rw [a] at u
    have v:=ih l (by intro j g;exact m (j+1+1) (by rw [List.length_cons];omega))
    have q:=mulWeak sq_nonneg (prodNN xs _) u v
    rw [prod,List.length_cons,show 2*(xs.length+1)=2*xs.length+1+1 by omega,
      Semiring.pow_succ (32*t),Semiring.pow_succ (32*t),chain,chain,←b]
    grind (ematch := 0)
#print axioms compare
end Depth

end Optical.Taper

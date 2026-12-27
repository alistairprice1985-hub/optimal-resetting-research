import BarrierCapHeat
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {l : Nat→R}
theorem Listed.zeros (o : Listed f M q n l) (p : Heat f M m)
    (j : 2≤i) (hn : i+k<n) (v : l (i+k)<y) :
    Roots (residual m M) (k+1) y (fun j=>l (i+j)) := by
  have hp (a : Nat) (h : a<k+1) : 0<l (i+a) := by
    have sg : 0≤l 0 := (o.contacts 0 (by omega)).1
    exact lt_of_le_of_lt sg (o.ordered (by omega) (by omega))
  constructor
  · intro a h
    refine ⟨hp a h,?_⟩
    by_cases u : a=k
    · rw [u];exact le_of_lt v
    exact le_of_lt (lt_trans (o.ordered (by omega) hn) v)
  · intro a b j r
    by_cases e : a=b
    · rw [e];exact le_refl _
    exact le_of_lt (o.ordered (by omega) (by omega))
  intro a b h t e
  have ab : a=b := by
    by_cases w : a=b
    · exact w
    have s : l (i+a)<l (i+b) := o.ordered (by omega) (by omega)
    rw [e] at s
    grind
  rw [ab,Nat.sub_self]
  have q := p.renew _ (hp _ t)
  rw [(o.contacts _ (by omega)).2] at q
  change m 0 (l (i+b))-M*(1-l (i+b)*m 0 (l (i+b)))=0
  grind
end BarrierCap

import BarrierCapPair
import BarrierCapCompare
import BarrierCapWindows
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
open Arbor
variable {l : Nat→R}
structure Heat (f : R→R) (M : R) (m : Nat→R→R) : Prop where
  renew : ∀ x,0<x → f x*(1-x*m 0 x)=m 0 x
  pos : ∀ x,0<x → 0≤m 0 x ∧ 0≤1-x*m 0 x
  inc : ∀ x y,0<x → x≤y → x*m 0 x≤y*m 0 y
  global : ∀ x,0<x → M≤f x
  major : Pair (residual m M) (envelope m M)

theorem heated (hc : CompleteUnit R) (med : Medium w₀ w₁ w₂ b c d e K)
    (obj : ∀ r,0<r → Short.RI.Mean w₀ w₁ w₂ b c d e r (f r))
    (o : Listed f M q n l) (hn : 2<n) :
    0<M ∧ ∃ m, Heat f M m := by
  obtain ⟨u,v,w⟩ := med.floor
  obtain ⟨i,j,r,m,t⟩ := med.lengths
  have a := graph u i j r v w m t
  let U := fun _ : Nat=>f
  have v : Physical c b d e (oriented b c w₀ w₁ w₂) U := fromMean a hc obj
  have z : 0<f (l 1) := Arbor.positive v hc a (o.positive (i:=0) (by omega)) j
  rw [(o.contacts 1 (by omega)).2] at z
  obtain ⟨p⟩ := a.family hc
  refine ⟨z,p.moment,p.renewal hc v,?_,fun _ _ i j => increases hc p m i j,
    o.global,curve hc p m z⟩
  intro x i
  exact ⟨((p.series x i).nn hc i 1).2.2.1 _ ⟨le_refl _,m⟩,hitNN hc m p 0 i⟩

theorem Heat.limit (p : Heat f M m) (mp : 0<M) (h : 0<ε) (u : ε≤1)
    (i : 0<x) (j : x≤y) (k : 4*y≤5*x)
    (eq : f x=M) (v : (1+ε)*M≤f y)
    (cap : 2^n*residual m M 0 y≤envelope m M 0 (3*x-2*y)) :
    2^n*ε≤14 := by
  let z := 3*x-2*y
  have t : 0<z := by unfold z;grind
  have w := lt_of_lt_of_le i j
  have a := p.renew x i
  rw [eq] at a
  have b := mul_le_mul_of_nonneg_right v (p.pos y w).2
  rw [p.renew _ w] at b
  have c := mul_le_mul_of_nonneg_right (p.global z t) (p.pos z t).2
  rw [p.renew _ t] at c
  exact comparison h u mp w i (z:=z) (by unfold z;grind) (by unfold z;grind)
    (p.pos x i).1 (p.pos y w).1 (p.pos z t).1 (p.pos x i).2 (p.pos y w).2 (p.pos z t).2
    a.symm b c (p.inc z x t (by unfold z;grind)) (High.pow_nn (by grind) _) cap
end BarrierCap

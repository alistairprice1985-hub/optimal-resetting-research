import ArborHit
import ArborFull
import ArborRegular
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Bridge
variable {W : Arbor.Tree R} {w₀ w₁ w₂ : R → R} {m m' : Table R}

theorem Family.hitPositive (a : Family c b d e W) (hc : CompleteUnit R)
    (n : Network c b d e W) (l : 0<c) (p : 0<s) :
    0<1-s*a.moment 0 s := by
  obtain ⟨C,B,D,E,q⟩ := n.four hc p
  have k := a.series _ p
  have z := k.eqn 0
  rw [k.seed] at z
  have v := solveFactor hc q z
  have := q.more hc n p l
  unfold Family.moment
  apply (mul_lt_mul_iff_of_pos_left (show 0<factor C B D E by grind)).mp
  rw [v]
  grind

theorem Family.solution (a : Family c b d e (oriented b c w₀ w₁ w₂)) (hc : CompleteUnit R)
    (n : Network c b d e (oriented b c w₀ w₁ w₂)) (l : 0<c) :
    ∃ M : Table R, (∀ s, 0<s → Mean w₀ w₁ w₂ b c d e s (M 0 s)) ∧
      ∀ n, Moments.Ladder M n := by
  have p : Generated a.moment (fun s => 1-s*a.moment 0 s) :=
    .sub (.const 1) (.mul .ident (.term 0))
  have t := p.inv (fun _ hs => a.hitPositive hc n l hs)
  obtain ⟨M,j,g⟩ := ((Generated.term 0).mul t).ladder (a.ladder hc)
  refine ⟨M,?_,g⟩
  intro s hs
  rw [j]
  have k := a.series s hs
  have z := k.eqn 0
  rw [k.seed] at z
  exact normalizeHit (hitBack z hc) hs (a.hitPositive hc n l hs)

structure Medium (w₀ w₁ w₂ : R → R) (b c d e K : R) : Prop where
  floor : Density 1 w₀ ∧ Density d w₁ ∧ Density e w₂
  ceiling : (∀ x, Inside 1 x → w₀ x≤K) ∧ (∀ x, Inside d x → w₁ x≤K) ∧
    (∀ x, Inside e x → w₂ x≤K)
  lengths : 0≤b ∧ 0<c ∧ b+c=1 ∧ 0≤d ∧ 0≤e

def Solution (w₀ w₁ w₂ : R → R) (b c d e K : R) (m : Table R) :=
  Geometry w₀ w₁ w₂ b c d e K m ∧ ∀ n, Moments.Ladder m n

theorem Medium.solution (d₀ : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R) :
    ∃ m, Solution w₀ w₁ w₂ b c d e K m := by
  obtain ⟨f,g,h⟩ := d₀.floor
  obtain ⟨t,u,v,z,j⟩ := d₀.lengths
  have n := graph f t u v g h z j
  obtain ⟨a⟩ := n.family hc
  obtain ⟨M,l,i⟩ := a.solution hc n u
  exact ⟨M,⟨d₀.floor,d₀.ceiling,d₀.lengths,l⟩,i⟩

theorem Solution.unique (x : Solution w₀ w₁ w₂ b c d e K m)
    (y : Solution w₀ w₁ w₂ b c d e K m') (hc : CompleteUnit R)
    (i : Nat) (p : 0<s) : m i s=m' i s := by
  apply (x.2 i).unique (y.2 i) _ i (le_refl _) s p
  intro t ht
  obtain ⟨f,g,h⟩ := x.1.floor
  obtain ⟨t1,u,v,z,j⟩ := x.1.lengths
  obtain ⟨C,B,D,E,q⟩ := (graph f t1 u v g h z j).four hc ht
  have l := q.value hc (x.1.expected _ ht)
  have r := q.value hc (y.1.expected _ ht)
  have a : t*m 0 t=t*m' 0 t := by grind
  have := congrArg (fun z => t⁻¹*z) a
  have := Field.inv_mul_cancel (show t≠0 by grind)
  grind

#print axioms Medium.solution
#print axioms Solution.unique

end Arbor

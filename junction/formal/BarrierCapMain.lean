import BarrierCapCount
import BarrierCapStart
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
open Arbor
variable {l : Nat → R}
theorem spacing (hc : CompleteUnit R) (o : Solution w₀ w₁ w₂ b c d e K m)
    (pd : 0<d) (pe : 0<e) (hk : 1≤K) (sel : L=1 ∨ L=d ∨ L=e)
    (h : 0<ε) (u : ε≤1) (qt : 1+ε≤q) (g : ∀ r,0<r → M≤m 0 r) :
    Spacing (m 0) M (K*L^2) q ε := by
  refine ⟨fun r hr eq=>location hc o hk g hr eq,?_⟩
  intro x y z i v w m₁ m₂ m₃
  have mp : 0<M := m₁ ▸ (survival hc o).1 x i
  have j := le_trans (mul_le_mul_of_nonneg_right qt (le_of_lt mp)) m₃
  exact ⟨start hc o pd pe hk sel h u g i v w m₁ m₂ j,
    (extract hc o pd pe).step hc i v w m₂ m₃ mp (by grind)⟩

theorem Listed.extend (h : Listed f M q n l) (i : ∀ r,0<r → f r=g r)
    (a : Spacing g M K q ε) : Spacing f M K q ε := by
  constructor
  · intro r j k;rw [i r j] at k;exact a.limit _ j k
  intro x y z u v w m₁ m₂ m₃
  rw [i x u] at m₁
  rw [i z (by grind)] at m₂
  rw [i y (by grind)] at m₃
  exact a.barrier _ _ _ u v w m₁ m₂ m₃

theorem Listed.spacing (o : Listed f M q n l)
    (hc : CompleteUnit R) (med : Medium w₀ w₁ w₂ b c d e K)
    (pd : 0<d) (pe : 0<e) (sel : L=1 ∨ L=d ∨ L=e)
    (obj : ∀ r,0<r → Mean w₀ w₁ w₂ b c d e r (f r))
    (h : 0<ε) (u : ε≤1) (qt : 1+ε≤q) :
    Spacing f M (K*L^2) q ε := by
  have z := med.solved hc
  have j (r) (p : 0<r) : f r=med.meanTable hc 0 r :=
    only hc med.floor.1 (K₁:=K) (K₂:=K)
      ⟨hc,pd,med.floor.2.1,med.ceiling.2.1⟩ ⟨hc,pe,med.floor.2.2,med.ceiling.2.2⟩
      med.lengths.1 med.lengths.2.1 med.lengths.2.2.1 (le_of_lt p) (obj _ p) (z.1.expected _ p)
  exact o.extend j (BarrierCap.spacing hc z pd pe med.bound sel h u qt (fun r hr=>by
    rw [←j r hr];exact o.global _ hr))

/-- Any one of the unit scale and the two arm lengths can be used.
In particular take their minimum. -/
theorem robust (hc : CompleteUnit R) (med : Medium w₀ w₁ w₂ b c d e K)
    (pd : 0<d) (pe : 0<e) (sel : L=1 ∨ L=d ∨ L=e)
    (obj : ∀ r,0<r → Mean w₀ w₁ w₂ b c d e r (f r))
    (o : Listed f M q n l) (qt : 2≤q) (budget : K*L^2≤q^k) : n≤k+24 := by
  have p : 0<L := by grind
  have a := med.bound
  exact o.count (o.spacing hc med pd pe sel obj zero_lt_one (le_refl _) (by grind))
    qt (mul_pos (by grind) (by have := mul_pos p p;grind)) budget
#print axioms robust
end BarrierCap

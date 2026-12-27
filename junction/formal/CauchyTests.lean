import CauchyComplex
import CauchyPartial
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Cauchy
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F R : Type} [Field F]

def test0 (bs : List F) (n : Nat) (xs : List F) (c z : F) :=
  roots bs z * recip xs z * pick xs (fun x ys => (c * minor (rows bs n) ys) / (z-x))

def test1 (bs : List F) (n : Nat) (xs : List F) (c w z : F) :=
  roots bs z * recip (w::xs) z * (1/(z-w) +
     pick xs (fun x ys => (c * minor (none::rows bs n) (w::ys)) / (z-x)))

theorem extra_test {bs : List F} {n : Nat} {xs : List F} {w c : F}
    (h : ∀ b ∈ bs, ∀ x ∈ w::xs, b+x ≠ 0)
    (hc : c * minor (none::rows bs n) xs = 1) :
    NoSimple (w::xs) (test1 bs n xs c w) := by
  apply (no_residue bs (n+1) (w::xs) c h).eq
  intro z _
  have p : (rows bs (n+1)).Perm (none::rows bs n) := by
    unfold rows
    rw [List.replicate_succ]
    exact List.perm_middle
  have e : ∀ ys, minor (rows bs (n+1)) ys = minor (none::rows bs n) ys :=
    fun ys => rows_perm entry p ys
  simp only [test1,pick,e,hc]

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Simultaneous normalized tests. Anchor need only satisfy the
two modulus inequalities in Ray.Anchor. Nodes may coincide. -/
theorem both (N : Ray F R) {bs : List F} {n : Nat} {xs : List F} {w : F}
    (len : bs.length + n + 1 = xs.length)
    (h : ∀ b ∈ bs, N.real b)
    (u : ∀ x ∈ xs, N.real x ∧ 0 < N.mag x ∧ N.mag x ≤ 1)
    (v : N.Anchor (rows bs n) w) :
    let rs := rows bs n
    let c := (minor (none::rs) xs)⁻¹
    c * minor (none::rs) xs = 1 ∧
    pick xs (fun _ ys => c * minor rs ys) = 1 ∧
    (∀ x ys, xs.Perm (x::ys) →
      N.mag (c * minor (none::rs) (w::ys)) ≤ 5 * (xs.length:R) * N.mag (c * minor rs ys)) ∧
    NoSimple xs (test0 bs n xs c) ∧ NoSimple (w::xs) (test1 bs n xs c w) := by
  have p (b : F) : some b ∈ rows bs n ↔ b ∈ bs := by simp [rows,List.mem_replicate]
  have hl : (rows bs n).length + 1 = xs.length := by simpa [rows] using len
  obtain ⟨hc,hs,hg⟩ := N.gamma hl (fun b hb => h b ((p b).mp hb)) u v
  have validX (b : F) (hb : b ∈ bs) (x : F) (hx : x ∈ xs) : b+x ≠ 0 := by
    have t := N.add (h b hb) (u x hx).1
    have := N.nn b
    have := (u x hx).2.1
    intro e
    rw [e,N.zero] at t
    grind
  refine ⟨hc,hs,hg,no_residue bs n xs _ validX,extra_test ?_ hc⟩
  intro b hb x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact v.validAt b ((p b).mpr hb)
  · exact validX b hb x hx

#print axioms both
#print axioms real_weights
#print axioms normalized
#print axioms repeated
#print axioms no_residue
end Cauchy

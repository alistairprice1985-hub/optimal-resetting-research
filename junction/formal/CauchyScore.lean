import CauchyTests
open Std Lean.Grind
namespace Cauchy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {F : Type} [Field F]

/-- Formal derivative by the product rule on the list of linear factors. -/
def prime : List F → F → F
 | [], _ => 0
 | b::bs, x => roots bs x + (b+x) * prime bs x

theorem flat_score (n : Nat) (x : F) : score (rows [] n) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : rows ([] : List F) (n+1) = none::rows [] n := by simp [rows,List.replicate_succ]
    unfold score at *
    rw [e,pick,term,ih]
    grind

theorem log_score {bs : List F} {x : F} (n : Nat) (h : ∀ b ∈ bs, b+x ≠ 0) :
    roots bs x ≠ 0 ∧ prime bs x = roots bs x * score (rows bs n) x := by
  induction bs with
  | nil => rw [prime,roots,flat_score]; grind
  | cons b bs ih =>
    obtain ⟨ne,e⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have v := h b (by simp)
    have i := Field.mul_inv_cancel v
    have t := congrArg (· * roots bs x) i
    have l : score (rows (b::bs) n) x = (b+x)⁻¹ + score (rows bs n) x := by
      unfold score
      rw [show rows (b::bs) n = some b::rows bs n by simp [rows],pick,term]
    rw [prime,roots,l,e]
    constructor
    · intro q
      have := congrArg (· * (b+x)⁻¹) q
      grind
    · grind

theorem permanent_identity {bs : List F} {x : F} {xs : List F}
    (n : Nat) (vx : ∀ b ∈ bs, b+x ≠ 0) (vs : ∀ y ∈ xs, ∀ b ∈ bs, b+y ≠ 0) (ne : x ∉ xs) :
    let rs := rows bs n
    pick xs (fun y ys => (minor rs xs - minor rs (x::ys))/(x-y)) =
      minor rs xs * (prime bs x / roots bs x) := by
  have p (b : F) : some b ∈ rows bs n ↔ b ∈ bs := by simp [rows,List.mem_replicate]
  have u : valid (rows bs n) x := fun b hb => vx b ((p b).mp hb)
  have v : ∀ y ∈ xs, valid (rows bs n) y := fun y hy b hb => vs y hy b ((p b).mp hb)
  obtain ⟨h,e⟩ := log_score n vx
  have t := congrArg (· * score (rows bs n) x) (Field.mul_inv_cancel h)
  dsimp only
  rw [cancellation u v ne,e,Field.div_eq_mul_inv]
  have j : roots bs x * score (rows bs n) x * (roots bs x)⁻¹ = score (rows bs n) x := by grind
  rw [j]

#print axioms permanent_identity
end Cauchy

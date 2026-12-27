import PrismPathBound
import MeshSelect
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}

theorem positiveBelow (hc : CompleteUnit R) (u : Density 1 w₀) (j i : Nat) :
    Below 1 (iter (kernel hc u).op (mono j) (i+1))
      (Short.Vol.scale (coeff (kernel hc u).op (mono j) 1 (i+1)) (mono 0)) := by
  let q := kernel hc u
  have h := admissible (q.op.poly j) i
  let f := q.I.T (wt q.w (iter q.op (mono j) i))
  have p : Reg 1 f := q.I.maps (q.closed h)
  have a : Nonneg 1 f := by
    apply q.I.nn (q.closed h)
    intro x hx
    exact mul_nonneg (le_trans zero_le_one (q.speed _ hx))
      (Short.Vol.nn (q.op.poly j) (powerNN 1 j) i x hx)
  obtain ⟨K,_,k⟩ := p.bound
  intro x hx
  have := (Pr.primitive p hc).increment hc hx.1 hx.2 (le_refl 1)
    (x:=0) (y:=K) (fun t i l => ⟨a t ⟨le_trans hx.1 i,l⟩,(k _ ⟨le_trans hx.1 i,l⟩).2⟩)
  change I f x ≤ I f 1*x^0
  rw [Semiring.pow_zero]
  grind

theorem tailCoeff (hc : CompleteUnit R) (u : Density 1 w₀) (j i n : Nat) :
    let q := (kernel hc u).op
    coeff q (mono j) 1 (n+(i+1))≤coeff q (mono j) 1 (i+1)*coeff q (mono 0) 1 n := by
  intro q
  have e (l : Nat) : iter q (mono j) (l+(i+1))=iter q (iter q (mono j) (i+1)) l := by
    induction l with
    | zero => rw [Nat.zero_add,iter]
    | succ l h => rw [Nat.succ_add,iter,h]; rfl
  unfold coeff
  rw [e]
  exact estimate (admissible (q.poly j) _) (q.poly 0) (positiveBelow hc u _ _) n 1
    (endpoint zero_le_one)

theorem quadratic (n : Nat) : (((n+2:Nat):R))*((n+1:Nat):R)≤4*2^n := by
  induction n with
  | zero => simp only [Semiring.natCast_succ,Semiring.natCast_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    cases n with
    | zero => simp only [Semiring.natCast_succ,Semiring.natCast_zero,Semiring.pow_succ,Semiring.pow_zero]; grind
    | succ n =>
      simp only [Semiring.natCast_succ] at ih ⊢
      rw [Semiring.pow_succ]
      have := cast_nn (R:=R) n
      have := sq_nonneg (a:=(n:R))
      grind
#print axioms tailCoeff
end Backdrop
end Prism

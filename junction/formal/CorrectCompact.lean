import CorrectLimit
import CoexistTransition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f e : Nat → R} {v : R} {σ : Nat → Nat}

def Cofinal (σ : Nat → Nat) := ∀ i, i ≤ σ i

theorem Cofinal.comp {τ : Nat → Nat} (s : Cofinal σ) (t : Cofinal τ) :
    Cofinal (fun i => σ (τ i)) := fun i => Nat.le_trans (t i) (s _)

theorem Late.pick {P : Nat → Prop} (u : Late P) (s : Cofinal σ) :
    Late (fun i => P (σ i)) := by
  obtain ⟨n,p⟩ := u
  exact ⟨n,fun i h => p _ (Nat.le_trans h (s i))⟩

theorem Lim.pick (u : Lim f v) (s : Cofinal σ) : Lim (fun i => f (σ i)) v :=
  fun _ p => (u _ p).pick s

/-- A cofinal extraction need not be injective. Every eventual inequality
and every existing limit passes to it. -/
theorem compact (hc : CompleteUnit R) (ep : ∀ i, 0 < e i) (el : Lim e 0)
    (fp : ∀ i, 0 ≤ f i) {L : R} (lp : 0 < L) (bound : Late (fun i => f i ≤ L)) :
    ∃ v σ, Cofinal σ ∧ Lim (fun i => f (σ i)) v := by
  classical
  let S := fun x => 0 ≤ x ∧ ∀ i, ∃ j, i ≤ j ∧ x ≤ f j
  have k : S 0 := ⟨le_refl _,fun i => ⟨i,Nat.le_refl _,fp i⟩⟩
  obtain ⟨v,w,u,a⟩ := Coexist.sup hc lp S k (by
    intro x h
    obtain ⟨n,p⟩ := bound
    obtain ⟨j,r,t⟩ := h.2 n
    exact ⟨h.1,le_trans t (p j r)⟩)
  have z (i : Nat) : ∃ j, i ≤ j ∧ DiskProof.Close v (e i) (f j) := by
    obtain ⟨x,g,h⟩ := a _ (ep i)
    have l : ∃ n, ∀ j, n ≤ j → f j < v+e i := by
      apply Classical.byContradiction
      intro neg
      have y : S (v+e i) := by
        refine ⟨by have := w.1; have := ep i; grind,?_⟩
        intro n
        apply Classical.byContradiction
        intro q
        apply neg
        refine ⟨n,?_⟩
        intro j p
        by_cases t : f j < v+e i
        · exact t
        exact False.elim (q ⟨j,p,by grind⟩)
      have := u _ y
      have := ep i
      grind
    obtain ⟨n,o⟩ := l
    obtain ⟨j,r,s⟩ := g.2 (i+n)
    exact ⟨j,by omega,lt_of_lt_of_le h s,o j (by omega)⟩
  let σ (i : Nat) := Classical.choose (z i)
  have spec (i : Nat) := Classical.choose_spec (z i)
  refine ⟨v,σ,fun i => (spec i).1,?_⟩
  intro δ p
  exact (el.up p).imp (fun i h => (spec i).2.grow (le_of_lt h))

theorem limitBound {g : Nat → R} {u : R} (p : Lim g u) (hu : 0 < u)
    (q : Lim f v) : ∃ L : R, 0 < L ∧ Late (fun i => f i ≤ L*g i) := by
  obtain ⟨d,l,h,_⟩ := smaller hu hu
  have s := sq_nonneg (a:=v)
  have t := sq_nonneg (a:=v-1)
  have b : 0 < v^2+1 := by grind
  let L := (v^2+1)/d
  have e : d*L = v^2+1 := by
    unfold L
    rw [Field.div_eq_mul_inv,show d*((v^2+1)*d⁻¹)=(v^2+1)*(d*d⁻¹) by grind,
      Field.mul_inv_cancel (a:=d) (by grind)]; grind
  have a : 0<L := (mul_lt_mul_iff_of_pos_left l).mp (by rw [e]; grind)
  refine ⟨L,a,((p.low h).and (q.up (show v<v^2+1 by grind))).imp ?_⟩
  intro i w
  have := mul_lt_mul_of_pos_right w.1 a
  have := w.2
  grind
#print axioms compact
end Correct

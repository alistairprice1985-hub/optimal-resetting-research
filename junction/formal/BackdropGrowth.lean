import BackdropCoeff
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

def Follows (α β : Nat → R) :=
  ∀ i n, α (n+(i+1)) ≤ α (i+1)*β n

theorem Follows.shifted (p : Follows α β) : Follows (shift α) β :=
  fun i n => p (i+1) n

theorem compareExpansion (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (b : High.Sum (term β (2*mag u)) t) (h : 0≤a)
    (e : ∀ i, α i≤a*β i*2^i) :
    mag (extension hc p u)≤a*t := by
  have y : 1*mag (extension hc p u)≤a*t := by
    apply (represents hc p u).limit.bound zero_lt_one
    intro n
    have v : Moments.partialSum (fun i => mag (real (α i)*pow u i)) n ≤
        Moments.partialSum (fun i => a*term β (2*mag u) i) n := by
      apply Count.sum_mono
      intro i _
      rw [magMul,magReal (p.nn i),magPow,term,Moments.pow_mul_base]
      have := mul_le_mul_of_nonneg_right (e i) (High.pow_nn (magNN u) i)
      grind
    rw [Count.sum_scale] at v
    rw [Semiring.one_mul]
    exact le_trans v (mul_le_mul_of_nonneg_left (b.1 n) h)
  rwa [Semiring.one_mul] at y

theorem master (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (q : Follows α β) (b : High.Sum (term β (2*mag u)) t)
    (_m : ∀ i,0≤β i) :
    mag (extension hc p.derived u)≤4*α 1*t ∧
    mag (extension hc p.derived.derived u)≤4*α 2*t ∧
    mag (extension hc p.derived.offset u)≤4*α 2*t ∧
    mag (extension hc p.offset.offset u)≤4*α 2*t := by
  have z : 0≤4*α 2 := by have := p.nn 2; grind
  have v : ∀ n, α (n+2)*((n+2:Nat):R)*((n+1:Nat):R) ≤ 4*α 2*β n*2^n := by
    intro n
    have := YLow.product (p.nn (n+2)) (mul_nonneg (cast_nn (n+2)) (cast_nn (n+1)))
      (q 1 n) (quadratic n)
    grind
  have d (n : Nat) : α (n+2)*((n+2:Nat):R) ≤ 4*α 2*β n*2^n := by
    have := mul_nonneg (mul_nonneg (p.nn (n+2)) (cast_nn (R:=R) (n+2))) (cast_nn (R:=R) n)
    have := v n
    simp only [Semiring.natCast_succ] at *
    grind
  refine ⟨compareExpansion hc p.derived b (by have := p.nn 1; grind) ?_,
    compareExpansion hc p.derived.derived b z v, compareExpansion hc p.derived.offset b z d,
    compareExpansion hc p.offset.offset b z ?_⟩
  · intro n
    have i : ((n+1:Nat):R)≤4*2^n := by
      have := quadratic (R:=R) n
      have := cast_nn (R:=R) n
      have := sq_nonneg (a:=(n:R))
      simp only [Semiring.natCast_succ] at *
      grind
    have := YLow.product (p.nn (n+1)) (cast_nn (n+1)) (q 0 n) i
    unfold Short.Taylor.delta; grind
  intro n
  have := d n
  have := mul_nonneg (p.nn (n+2)) (cast_nn (R:=R) n)
  have := p.nn (n+2)
  simp only [Short.Taylor.shift,Semiring.natCast_succ] at *
  grind

theorem expandOnce (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (u : C R) :
    extension hc p u=real (α 0)+u*extension hc p.offset u := by
  have h := (represents hc p u).tail
  have l := ((represents hc p.offset u).left u)
  have a := h.unique (l.eq (by
    intro i
    unfold Short.Taylor.shift
    rw [Bridge.pow]
    apply Bridge.ext <;> simp <;> grind))
  rw [Bridge.pow] at a
  rw [←a]
  apply Bridge.ext <;> simp <;> grind
#print axioms master
end Backdrop
end Prism

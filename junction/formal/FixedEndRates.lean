import FixedEndHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End.Material
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

variable (a₀ : Material G₀ κ ℓ B K e Δ T mode)

theorem low (hp : Deck (2*n) (64*z) p) (hx : 1≤x) (cut : e*x≤1)
    (hr : 0≤r) (eq : r*B=x^2-1) :
    8*e*(x^2-1) ≤ a₀.Y p r ∧
    ∀ q, 1≤q → 8192*q*B≤e*T →
      (e*q*(x^2-1) ≤ 1 → 8*q*(x^2-1) ≤ a₀.Y p r) ∧
      (1 ≤ e*q*(x^2-1) → 8 ≤ e*a₀.Y p r) := by
  let w := a₀.toBase
  have b := a₀.setup
  have bp : 0<B := by have := b.bp;grind
  obtain ⟨v⟩ := solverExists (a₀.toBase.arm p hp)
  obtain ⟨F,i₁,i₂,i₃,i₄⟩ := v.traces hr
  have tr : Trace (retip B T (a₀.family.js p)) (κ*ℓ) T r (v.f r).val F :=
    ⟨a₀.toBase.arm p hp,hr,i₁,i₂,i₃⟩
  have u := a₀.shift hp v hr hx (b.inside cut) eq
  rw [←i₄] at u
  by_cases one : e=1
  · rw [one,Semiring.one_mul] at cut
    have x₁ : x=1 := by grind
    have n₀ := tr.neg (x:=0) ⟨le_refl _,le_of_lt tr.d.len⟩
    rw [x₁] at u ⊢
    refine ⟨by grind,?_⟩
    intro q _ _
    constructor <;> intro h <;> grind
  have i := a₀.toBase.patch hp one
  have j := i.short tr b.ep cut eq hx w.cap bp
  have nn : 0≤x^2-1 := by have := mul_nonneg hr (le_of_lt bp);grind
  have s := mul_le_mul_of_nonneg_right b.tiny1 (show 0≤x-1 by grind)
  have a := mul_le_mul_of_nonneg_left s (le_of_lt b.ep)
  have c := mul_nonneg (show 0≤x-1 by grind) (show 0≤x by grind)
  have m := mul_le_mul_of_nonneg_left (show x-1≤x^2-1 by grind) (le_of_lt b.ep)

  have n₁ := mul_nonneg (le_of_lt b.ep) nn
  constructor
  · grind (ematch := 0)
  intro q hq large
  have m₁ := mul_le_mul_of_nonneg_right (le_trans b.top hq) nn
  have c₀ := i.long tr b.ep eq hq large bp
  constructor
  · intro t
    have := c₀.1 t
    grind (ematch := 0)
  intro t
  have z := c₀.2 t
  have y := mul_le_mul_of_nonneg_left u (le_of_lt b.ep)
  have z₁ : e*ε*(x-1)≤1 := by have := b.ep;grind (ematch := 0)
  have k := mul_le_mul_of_nonneg_left z₁ (le_of_lt b.ep)
  have := b.top
  grind (ematch := 0)

noncomputable def short : ShortArm G₀ κ ℓ B K e mode where
  toEndArm := a₀.arm
  low := fun _ hp _ _ i j k l=>(a₀.low hp i j k l).1

noncomputable def long (hq : 1≤q) (large : 8192*q*B≤e*T) :
    LongArm G₀ κ ℓ B K e q mode where
  toEndArm := a₀.arm
  low := fun _ hp _ _ i j k l=>(a₀.low hp i j k l).2 q hq large
  mass := fun _ hp=>a₀.mass hp hq large

#print axioms low
#print axioms short
#print axioms long
end Optical.Taper.End.Material

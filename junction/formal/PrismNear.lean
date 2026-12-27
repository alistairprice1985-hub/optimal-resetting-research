import PrismLocal
import PrismPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem quarterSeries (u : ∀ i,0≤α₀ i) (h : ∀ i,2*α₀ (i+1)≤K*α₀ i)
    (a : Realizes α₀ U) (hr : 0≤r) (l : 2*K*r≤1) :
    3*(U r).v≤4*α₀ 0 := by
  have v := geometric u h hr l
  apply High.mulSup (a.val r hr).2 (show (0:R)<3 by grind)
  intro n
  let f := term α₀ r
  have z : 0≤f n := mul_nonneg (u _) (High.pow_nn hr _)
  have y : 3*Moments.partialSum f n+4*f n≤4*α₀ 0 := by
    clear z
    induction n with
    | zero => simp only [f,term,Semiring.pow_zero,Moments.partialSum]; grind
    | succ n ih =>
      have t : 4*f (n+1)≤f n := v n
      rw [Moments.partialSum]; grind
  change 3*Moments.partialSum f n≤_
  grind

theorem Frame.near (p : Frame L ρ T φ) (hc : CompleteUnit R) (m : L≤1)
    (u : ∀ x,Inside L x → ρ x≤K) (a : 0≤r) (s : 2*K*r≤1) :
    0≤(T r).C.v ∧ 3*(T r).C.v≤4 ∧ 0≤(T r).S.v ∧ 3*(T r).S.v≤4*L := by
  let κ := kernel hc p.density
  have y (n i : Nat) : 0≤coeff κ.op (mono n) L i :=
    nn (κ.op.poly n) (powerNN L n) i _ (endpoint p.length)
  have c := p.cos hc p.density
  have b := p.sin hc p.density
  refine ⟨(c.signs _ a).2.1,?_,(b.signs _ a).2.1,?_⟩
  · have z := quarterSeries (y 0) (ratio (κ:=κ) u p.length m (by grind) (by
      simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind)) c a s
    rw [show coeff κ.op (mono 0) L 0=1 from Semiring.pow_zero _] at z
    grind
  have z := quarterSeries (y 1) (fun i => by
    have := ratio (n:=1) (κ:=κ) u p.length m (D:=6) (by grind) (by
      simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind) i
    have := y 1 (i+1); grind) b a s
  rw [show coeff κ.op (mono 1) L 0=L by change L^1=L; grind] at z
  exact z

theorem pairCap (p : 0≤x) (q : 3*x≤4) (u : 0≤y) (v : 3*y≤4) :
    0≤x*y ∧ x*y≤2 := by
  have := mul_le_mul_of_nonneg_right q u
  exact ⟨mul_nonneg p u,by grind⟩

end Prism

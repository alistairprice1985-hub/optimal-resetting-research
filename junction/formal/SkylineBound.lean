import SkylineAxis
import SkylineElastic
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
open Bridge DiskProof
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem Line.sky (g : Line U p₁) (hk : 0<K) (q : 0≤c) (h : 0<δ)
    (u : Prism.Radial (K⁻¹*(32*δ)) U) :
    ∃ f,Sky δ f ∧ ∀ x,0<x → (f (real x)).re=c*(U (K⁻¹*x)).v := by
  let f := fun z => real c*p₁ (real K⁻¹*z)
  have i := inv_pos_iff.mpr hk
  have e (x : R) : f (real x)=real c*p₁ (real (K⁻¹*x)) := by
    unfold f
    rw [show real K⁻¹*real x=real (K⁻¹*x) by apply Bridge.ext <;> simp <;> grind]
  have a (x : R) (j : 0<x) : (f (real x)).re=c*(U (K⁻¹*x)).v := by
    rw [e,g.agree _ (le_of_lt (mul_pos i j))]; simp; grind
  refine ⟨f,⟨?_,?_,?_⟩,a⟩
  · have k : Bridge.Entire f := (Bridge.Entire.const _).mul
      (composeEntire g.entire ((Bridge.Entire.const _).mul Bridge.Entire.id))
    obtain ⟨_,v⟩ := k
    exact fun z j => (v j z).primal
  · intro x; rw [e]; simp [g.flat]; grind
  intro z l
  rw [a _ (by grind)]
  unfold f
  rw [magMul,magReal q]
  have k := g.bound (real K⁻¹*z)
  rw [magMul,magReal (le_of_lt i)] at k
  have y := mul_le_mul_of_nonneg_left l (le_of_lt i)
  have w := g.mono _ (9*(K⁻¹*(32*δ))) (mul_nonneg (le_of_lt i) (magNN z)) (by grind)
  have j := (u _ (by have := mul_pos i h; grind) (le_refl _)).2
  have := mul_le_mul_of_nonneg_left (le_trans k (le_trans w j)) q
  grind

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.belowGates (hc : CompleteUnit R) (hr : 0<r) (eq : 2*(φ₁ r+φ₂ r)≤3) :
    Radial r P ∧ Radial r (fun t => (T t).S) ∧
      Radial r (fun t => High.via (T₁ t) (T₂ t)) ∧
      Radial r (fun t => High.both (T₁ t) (T₂ t)) := by
  obtain ⟨a,b⟩ := p₀.path.profiles hc
  obtain ⟨c,d⟩ := p₀.first.profiles hc
  have z := (p₀.second.profiles hc).2
  have h := High.path (le_of_lt hr) (p₀.first.valid hc hr) (p₀.second.valid hc hr)
  obtain ⟨v,u,t⟩ := combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path hr
  refine ⟨p₀.shift hc hr (a.growth hr (a:=φ₁ r+φ₂ r+2) ?_ (by grind)),
    b.growth hr (a:=φ₁ r+φ₂ r+1) ?_ (by grind),
    (c.mul z).growth hr h.vu (by grind),(d.mul z).growth hr h.wu (by grind)⟩
  · unfold High.AtMost; rw [v,u]; exact h.cu
  rw [t]; exact h.su

#print axioms Physical.belowGates

end Prism

import PrismTower
import PrismAdmittance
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

open Bridge Witness Moments
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable [Euclidean R]
theorem Load.value (p : Load L K ρ U) (hc : CompleteUnit R) (hl : 0<L)
    {z : Matrix R} (ht : 0<t) (h : Basis L t ρ z) : t*(U t).v=Arbor.load z := by
  rcases p.actual 1 zero_lt_one with ⟨l,_⟩|⟨_,q,_⟩
  · grind
  have j := h.leaf hc (q.leaf (le_of_lt ht) 1)
  rw [p.agrees q ht]
  grind

theorem Load.tower (p : Load L K ρ U) (hc : CompleteUnit R) : Tower (fun t => (U t).v) := by
  rcases p.actual 1 zero_lt_one with ⟨l,_⟩|⟨v,_,_⟩
  · obtain ⟨f,j,d⟩ := Tower.const (0:R)
    refine ⟨f,?_,d⟩
    intro t ht
    dsimp only; rw [j t ht]
    rcases p.actual t ht with ⟨_,z⟩|⟨v,_,_⟩
    · rw [z]; rfl
    have := v.len; grind
  obtain ⟨a⟩ := (networkArm v.speed v.len).family hc
  refine ⟨a.armJet,?_,a.armLadder hc v.len v.speed⟩
  intro t ht
  obtain ⟨z,h⟩ := Arbor.basis hc (le_of_lt v.len) v.speed ht
  have u := a.load hc ht h
  have b := u.trans (p.value hc v.len ht h).symm
  have := congrArg (fun x => t⁻¹*x) b
  have := Field.inv_mul_cancel (show t≠0 by grind)
  grind

theorem Load.side (p : Load L K ρ U) (hc : CompleteUnit R) (hl : 0<L) (hk : 1≤K)
    (hs : 0<s) : ∃ Y : Table R, (∀ n,Ladder Y n) ∧
    (∀ t,0<t → Y 0 t=K⁻¹*(U (K⁻¹*t)).v) ∧ SideValue L K ρ Y ∧ ArmAt Y s := by
  obtain ⟨f,h,j⟩ := p.tower hc
  have i := (inverseScale hk).1
  have g : ∀ t,0<t → Witness.normalized K f 0 t=K⁻¹*(U (K⁻¹*t)).v := by
    intro t ht
    rw [Witness.normalized,resize,h _ (mul_pos i ht),Semiring.pow_zero,Semiring.mul_one]
  have w := mul_pos i hs
  rcases p.actual _ w with ⟨_,_⟩|⟨v,q,y⟩
  · grind
  refine ⟨_,fun n => normalizeLadder hk (j n),g,?_,?_,by rw [g s hs]; exact (p.cap (by grind) hs).2⟩
  · intro t ht
    obtain ⟨z,b⟩ := Arbor.basis hc (le_of_lt hl) v.speed (mul_pos i ht)
    exact ⟨_,b,by rw [g t ht,←p.value hc hl (mul_pos i ht) b]; grind⟩
  have e := ((curveJet (j 2)).agree p.curve h w).trans y
  have l : jet (Witness.normalized K f) s=q.scaledJet s := by
    obtain ⟨a,b,c⟩ := show (jet f (K⁻¹*s)).v=(q.model.X (K⁻¹*s)).v ∧
        (jet f (K⁻¹*s)).d=(q.model.X (K⁻¹*s)).d ∧
        (jet f (K⁻¹*s)).dd=(q.model.X (K⁻¹*s)).dd by rw [e]; exact ⟨rfl,rfl,rfl⟩
    change f _ _=q.model.rho _ at a
    change -f _ _= -q.model.loss _ at b
    change 2*f _ _=2*q.model.energy _ at c
    simp only [jet,Witness.normalized,resize,Solver.scaledJet,Semiring.pow_zero]
    grind
  rw [l]
  exact ⟨_,_,q.mixture (le_of_lt hs)⟩

#print axioms Load.side

end Prism

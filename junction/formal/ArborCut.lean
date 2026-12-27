import ArborFlow
import RegSolve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

theorem restrictReg (p : Reg L f) (h : a≤L) : Reg a f := by
  intro e pe
  obtain ⟨F,t⟩ := p e pe
  exact ⟨F,fun _ _ l r k => t.inc _ _ l r (le_trans k h),
    fun _ _ l r k => t.diff _ _ l r (le_trans k h)⟩

theorem restrictPr (p : Pr L F f) (h : a≤L) : Pr a F f :=
  ⟨restrictReg p.ok h,fun x i => p.eqn x ⟨i.1,le_trans i.2 h⟩⟩

theorem Poisson.cut (p : Poisson L s ρ u F f) (l : 0≤a) (h : a≤L) :
    Poisson a s ρ u F f :=
  ⟨l,fun _ i => p.floor _ ⟨i.1,le_trans i.2 h⟩,restrictPr p.position h,restrictPr p.slope h⟩

theorem Current.cut {P Q : Nat → Tree R} {W : Tree R} {d' e' : R}
    (p : Current c b d e s W P Q N) (l : 0≤d') (h : d'≤d) (r : 0≤e') (t : e'≤e) :
    Current c b d' e' s W P Q N :=
  ⟨p.seed,p.trunk,p.bridge,fun _ i => (p.back _ i).cut l h,
    fun _ i => (p.side _ i).cut r t,p.flux,p.killed⟩

theorem line (hc : CompleteUnit R) (hs : 0<s)
    (w : ∀ x, Inside L x → 1≤ρ x) (a1 : 0≤a) (b1 : 0≤b) :
    Trial L s ρ (fun x => a+b*x) (fun _ => b) := by
  have p := (Pr.const (L:=L) hc a).plus ((Pr.ident hc).scale hc b) hc
  simp only [show ∀ z : R, 0+z=z by intro; grind,Semiring.mul_one] at p
  have k : Nonneg L (fun x => a+b*x) := fun x i => by
    have := mul_nonneg b1 i.1
    dsimp
    grind
  refine ⟨p,k,_,Pr.const hc b,?_⟩
  intro x i
  have := mul_nonneg (mul_nonneg (le_of_lt hs) (le_trans zero_le_one (w x i))) (k x i)
  dsimp at *
  grind

theorem ramp (hc : CompleteUnit R) (hs : 0<s)
    (w : ∀ x, Inside L x → 1≤ρ x) (a1 : 0≤a) :
    Trial L s ρ (fun x => a+x) (fun _ => 1) := by
  have h := line hc hs w a1 (zero_le_one (R:=R))
  simp only [Semiring.one_mul] at h
  exact h

theorem flat (hc : CompleteUnit R) (hs : 0<s)
    (w : ∀ x, Inside L x → 1≤ρ x) (a1 : 0≤a) :
    Trial L s ρ (fun _ => a) (fun _ => 0) := by
  have h := line hc hs w a1 (le_refl (0:R))
  simp only [Semiring.zero_mul,Semiring.add_zero] at h
  exact h

theorem root (hc : CompleteUnit R) (hs : 0<s)
    (w : ∀ x, Inside L x → 1≤ρ x) :
    Trial L s ρ (fun x => x) (fun _ => 1) := by
  have h := ramp hc hs w (le_refl (0:R))
  simp only [show ∀ z : R, 0+z=z by intro; grind] at h
  exact h

end Arbor

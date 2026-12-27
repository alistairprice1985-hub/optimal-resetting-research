import ArborNetwork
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

variable {W : Tree R} {P Q : Nat → Tree R}

def unit (R : Type) [Field R] : Tree R := ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩

structure Series (c b d e s : R) (W : Tree R) (P Q : Nat → Tree R) : Prop where
  seed : P 0=unit R
  eqn : ∀ i, Equation c b d e s W (P i) (P (i+1)) (Q (i+1))

theorem Series.current (p : Series c b d e s W P Q) (N : Nat) :
    Current c b d e s W P Q N ∧ Closed d e Q N :=
  ⟨⟨p.seed,fun i _ => (p.eqn i).trunk,fun i _ => (p.eqn i).bridge,
    fun i _ => (p.eqn i).back,fun i _ => (p.eqn i).side,
    fun i _ => (p.eqn i).joined,fun i _ => (p.eqn i).target⟩,
    fun i _ => (p.eqn i).reflecting.1,fun i _ => (p.eqn i).reflecting.2⟩

theorem Network.series (p : Network c b d e W) (hc : CompleteUnit R) (hs : 0≤s) :
    ∃ P Q, Series c b d e s W P Q := by
  classical
  let E := { U : Tree R // RegTree c b d e U }
  have step : ∀ U : E, ∃ V : E × Tree R, Equation c b d e s W U.val V.1.val V.2 := by
    intro U
    obtain ⟨V,H,t⟩ := p.solve hc hs U.property
    exact ⟨(⟨V,t.reg hc⟩,H),t⟩
  let initial : E := ⟨unit R,regularC 1,regularC 1,regularC 1,regularC 1⟩
  let J : Nat → E × Tree R :=
    Nat.rec (motive:=fun _ => E × Tree R) (initial,unit R)
      (fun _ z => Classical.choose (step z.1))
  exact ⟨fun i => (J i).1.val,fun i => (J i).2,rfl,
    fun i => Classical.choose_spec (step (J i).1)⟩

structure Family (c b d e : R) (W : Tree R) where
  P : R → Nat → Tree R
  Q : R → Nat → Tree R
  series : ∀ t, 0<t → Series c b d e t W (P t) (Q t)

theorem Network.family (p : Network c b d e W) (hc : CompleteUnit R) :
    Nonempty (Family c b d e W) := by
  classical
  have h : ∀ s, ∃ P Q, 0<s → Series c b d e s W P Q := by
    intro s
    by_cases t : 0<s
    · obtain ⟨P,Q,f⟩ := p.series hc (le_of_lt t)
      exact ⟨P,Q,fun _ => f⟩
    exact ⟨fun _ => unit _,fun _ => unit _,fun q => False.elim (t q)⟩
  exact ⟨fun t => Classical.choose (h t),
    fun t => Classical.choose (Classical.choose_spec (h t)),
    fun t => Classical.choose_spec (Classical.choose_spec (h t))⟩

#print axioms Network.family

end Arbor

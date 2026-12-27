import BackdropTriple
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
open Witness (Size J2)

variable {μ ω : Nat → R} {F G : Triple R}
noncomputable def poles (μ ω : Nat → R) : Triple R :=
  ⟨Pole.value μ (Pole.residues ω),fun z => real (-1)*Pole.squareValue μ (Pole.residues ω) z,
    fun z => real 2*Pole.cubeValue μ (Pole.residues ω) z⟩

theorem polesGood (h : Pole.Regular μ (Pole.residues ω) u) : Good (poles μ ω) u := by
  refine ⟨h.der1,?_,?_⟩
  · have f := (Deriv.const (u:=u) (real (-1))).mul h.der2
    rw [show ∀ z w : C R, real (-1)*(real (-2)*z)+real 0*w=real 2*z by
      intros; apply Bridge.ext <;> simp <;> grind] at f
    exact f
  intro n
  have g := h.germs n
  exact ⟨g.1,(Germ.const _).mul g.2,(Germ.const _).mul (h.germ3 n)⟩

def piece (S : J2 R) (p q r : C R) :=
  (S.value*S.second+real 2*S.first*S.first)*p+
  (real (-4)*S.value*S.first)*q+(real 2*S.value*S.value)*r

def mixed (F : Triple R) (μ ω : Nat → R) (u : C R) (i : Nat) :=
  piece (F.atPoint u) (Pole.terms μ (Pole.residues ω) u i)
    (Pole.squareTerms μ (Pole.residues ω) u i)
    (Pole.cubeTerms μ (Pole.residues ω) u i)

theorem pieces (h : Pole.Regular μ (Pole.residues ω) u) (F : Triple R) :
    Summed (mixed F μ ω u) (op F (prod F (poles μ ω)) u) := by
  have v := ((h.sum1.left (F.val u*F.dd u+real 2*F.d u*F.d u)).add
    (h.sum2.left (real (-4)*F.val u*F.d u))).add
    (h.sum3.left (real 2*F.val u*F.val u))
  have a : op F (prod F (poles μ ω)) u=
      (F.val u*F.dd u+real 2*F.d u*F.d u)*Pole.value μ (Pole.residues ω) u+
      real (-4)*F.val u*F.d u*Pole.squareValue μ (Pole.residues ω) u+
      real 2*F.val u*F.val u*Pole.cubeValue μ (Pole.residues ω) u := by
    apply Bridge.ext <;> simp [op,prod,poles] <;> grind
  rw [a]
  exact v

noncomputable def full (F G : Triple R) (μ ω : Nat → R) :=
  plus G (prod F (poles μ ω))

theorem separate (F G : Triple R) (μ ω : Nat → R) (z : C R) :
    op F (full F G μ ω) z=op F G z+op F (prod F (poles μ ω)) z := by
  apply Bridge.ext <;> simp [op,full,plus] <;> grind

theorem Good.full (p : Good F u) (q : Good G u) (h : Pole.Regular μ (Pole.residues ω) u) :
    Good (full F G μ ω) u := q.plus (p.prod (polesGood h))
#print axioms pieces
end Backdrop
end Prism

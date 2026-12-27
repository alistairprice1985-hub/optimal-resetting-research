import ArborWronskian
import ArborLadder
import MomentsRenewal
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

def load (m : Matrix R) := m.E*m.D⁻¹

def factor (C B D E : Matrix R) :=
  C.D*(B.D+B.S*load D)+C.S*(B.E+B.C*load D+load E*(B.D+B.S*load D))

variable {W P Q : Tree R} {C₀ B₀ D₀ E₀ : Matrix R}

structure Four (c b d e s : R) (W : Tree R) (C B D E : Matrix R) : Prop where
  trunk : Basis c s W.trunk C
  bridge : Basis b s W.bridge B
  back : Basis d s W.back D
  side : Basis e s W.side E

theorem solveFactor (hc : CompleteUnit R) (h : Four c b d e s W C₀ B₀ D₀ E₀)
    (u : Equation c b d e s W (unit R) P Q) :
    factor C₀ B₀ D₀ E₀ * (1-s*P.back 0)=1 := by
  obtain ⟨j,_⟩ := h.trunk.path (Hom.hit u.trunk hc) hc
  obtain ⟨k,l⟩ := h.bridge.path (Hom.hit u.bridge hc) hc
  have a := h.back.neumann (Hom.hit u.back hc) hc
    (by unfold slope; rw [u.reflecting.1]; grind)
  have b1 := h.side.neumann (Hom.hit u.side hc) hc
    (by unfold slope; rw [u.reflecting.2]; grind)
  obtain ⟨⟨f,g⟩,t,v,y⟩ := u.joined
  have i1 : hit s P.bridge b=1-s*P.back 0 := by unfold hit; rw [t]
  have i2 : slope s Q.bridge b= -(load D₀)*(1-s*P.back 0) := by
    change slope s Q.bridge b= -(load D₀)*hit s P.back 0
    unfold load; rw [←a]; unfold slope; rw [y]
  have i3 : hit s P.trunk c=(B₀.D+B₀.S*load D₀)*(1-s*P.back 0) := by
    have z : hit s P.trunk c=hit s P.bridge 0 := by unfold hit; rw [f]
    rw [z,k,i1,i2]; grind
  have i4 : slope s Q.trunk c= slope s Q.bridge 0+ -(load E₀)*hit s P.trunk c := by
    unfold load
    rw [show hit s P.trunk c=hit s P.side 0 by unfold hit; rw [g],←b1]
    unfold slope
    rw [v]; grind
  rw [i4,i3,l,i1,i2,show hit s P.trunk 0=1 by unfold hit; rw [u.target]; grind] at j
  unfold factor
  grind

def Physical (c b d e : R) (W : Tree R) (m : Nat → R → R) :=
  ∀ s, 0<s → ∃ C B D E, Four c b d e s W C B D E ∧
    1+s*m 0 s=factor C B D E

theorem Family.renewal {m : Nat → R → R} (p : Family c b d e W)
    (hc : CompleteUnit R) (h : Physical c b d e W m) :
    Moments.Renewal m p.moment := by
  intro s hs
  obtain ⟨C,B,D,E,t,r⟩ := h s hs
  have j := (p.series s hs).eqn 0
  rw [(p.series s hs).seed] at j
  have y := solveFactor hc t j
  rw [←r] at y
  unfold Family.moment
  have z : s*(m 0 s*(1-s*(p.P s 1).back 0)-(p.P s 1).back 0)=0 := by grind
  have := congrArg (fun x => s⁻¹*x) z
  have := Field.inv_mul_cancel (show s≠0 by grind)
  grind

#print axioms Family.renewal

end Arbor

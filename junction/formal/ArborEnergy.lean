import ArborFactor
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

inductive Face
| left
| right
| free

def Fit (o : Face) (L : R) (F f : R → R) :=
  match o with
  | .left => F 0=1 ∧ F L=0
  | .right => F 0=0 ∧ F L=1
  | .free => f 0=0 ∧ F L=1

def current (o : Face) (L : R) (f : R → R) :=
  match o with
  | .left => -f 0
  | _ => f L

variable {o : Face}

theorem Fit.cross (p : Fit o L F f) (q : Fit o L G g) :
    (2*F L-G L)*g L-(2*F 0-G 0)*g 0=current o L g := by
  cases o <;> simp only [Fit,current] at * <;> grind

def mass (ρ F : R → R) := fun x => ρ x*F x^2
def square (f : R → R) := fun x => f x^2

theorem densities (p : Density L ρ) (hc : CompleteUnit R) (h : Hom L r ρ F f) :
    Reg L (square f) ∧ Reg L (mass ρ F) := by
  have a := h.value.reg hc
  have b := h.value.ok
  rw [show square f=wt f f by funext x; unfold square wt; grind,
    show mass ρ F=wt ρ (wt F F) by funext x; unfold mass wt; grind]
  exact ⟨b.mul b,p.variation.mul (a.mul a)⟩

theorem energyUpper (p : Density L ρ) (hc : CompleteUnit R) (l : 0≤L)
    (h : Hom L r ρ F f) (i : Fit o L F f)
    (k : Hom L t ρ G g) (j : Fit o L G g) (z : 0<t) :
    current o L g ≤ I (square f) L+t*I (mass ρ F) L := by
  obtain ⟨a,b⟩ := densities p hc h
  have A := (Pr.primitive a hc).plus ((Pr.primitive b hc).scale hc t) hc
  have B := ((h.value.scale hc 2).minus k.value hc).product k.deriv hc
  have y := down (A.minus B hc) hc (le_refl _) l (le_refl _) (a:=0)
    (fun x lo hi => by
      have nn := le_trans zero_le_one (p.floor x ⟨lo,hi⟩)
      have := mul_nonneg (mul_nonneg (le_of_lt z) nn) (sq_nonneg (a:=F x-G x))
      have := sq_nonneg (a:=f x-g x)
      unfold flux square mass
      grind)
  rw [a.zero hc l,b.zero hc l] at y
  rw [←i.cross j]
  grind

theorem energyValue (p : Density L ρ) (hc : CompleteUnit R) (l : 0≤L)
    (h : Hom L r ρ F f) (i : Fit o L F f) :
    current o L f = I (square f) L+r*I (mass ρ F) L := by
  obtain ⟨a,b⟩ := densities p hc h
  have y := (h.value.product h.deriv hc).eqn L ⟨l,le_refl _⟩
  rw [show flux F f f (fun x => r*ρ x*F x) =
      (fun x => square f x+r*mass ρ F x) by funext x; unfold flux square mass; grind,
    a.linI b hc r ⟨l,le_refl _⟩] at y
  rw [←i.cross i]
  grind

theorem iPos (h : Reg L F) (hc : CompleteUnit R) (l : 0≤L) (b : Nonneg L F) :
    0≤I F L := by
  have y := down (Pr.primitive h hc) hc (le_refl _) l (le_refl _) (a:=0)
    (fun x j k => b x ⟨j,k⟩)
  rw [h.zero hc l] at y
  grind

#print axioms energyUpper

end Arbor

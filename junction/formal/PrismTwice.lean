import PrismEntire
import BridgeCubeGerm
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
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {Ω : C R → Prop} {f₃ : Map R}
def Twice (Ω : C R → Prop) (f : Map R) :=
  ∃ d e,∀ z,Ω z → ∀ n,Analytic n f d z ∧ Analytic n d e z

theorem Twice.mul (a : Twice Ω f₀) (b : Twice Ω f₁) : Twice Ω (fun z => f₀ z*f₁ z) := by
  obtain ⟨_,_,u⟩ := a
  obtain ⟨_,_,v⟩ := b
  exact ⟨_,_,fun z h n =>
    let ⟨d,e⟩ := u z h n
    let ⟨j,k⟩ := v z h n
    ⟨d.mul j,(d.mul k).add (e.mul j)⟩⟩

theorem Twice.add (a : Twice Ω f₀) (b : Twice Ω f₁) : Twice Ω (fun z => f₀ z+f₁ z) := by
  obtain ⟨_,_,u⟩ := a
  obtain ⟨_,_,v⟩ := b
  exact ⟨_,_,fun z h n => ⟨(u z h n).1.add (v z h n).1,(u z h n).2.add (v z h n).2⟩⟩

theorem Twice.const (x : C R) : Twice Ω (fun _ => x) :=
  ⟨_,_,fun _ _ _ => ⟨Analytic.const _,Analytic.const _⟩⟩
theorem Twice.id : Twice Ω (fun z => z) :=
  ⟨_,_,fun _ _ _ => ⟨Analytic.id,Analytic.const _⟩⟩

theorem chain (a : Analytic n f₀ f₁ (f₂ z₀)) (b : Analytic n f₂ f₃ z₀) :
    Analytic n (fun z => f₀ (f₂ z)) (fun z => f₃ z*f₁ (f₂ z)) z₀ :=
  ⟨a.diff.comp b.diff,b.regular.mul (a.regular.comp b.primal),a.primal.comp b.primal⟩

theorem Twice.compose (a : Twice (fun _ => True) f₀) (b : Twice Ω f₁) :
    Twice Ω (fun z => f₀ (f₁ z)) := by
  obtain ⟨_,_,u⟩ := a
  obtain ⟨_,_,v⟩ := b
  exact ⟨_,_,fun z h n =>
    let ⟨d,e⟩ := u (f₁ z) trivial n
    let ⟨j,k⟩ := v z h n
    ⟨chain d j,k.mul (chain e j)⟩⟩

theorem lifted (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (n : Nat) (z : C R) :
    Analytic n (extension hc p) (extension hc p.derived) z := by
  refine ⟨?_,extensionGerm hc p.derived z n,extensionGerm hc p z n⟩
  rw [←origin hc p z]
  exact ⟨_,shifted hc p z 0,regular hc p z 3 1,derivative hc p z⟩

theorem seriesTwice (hc : CompleteUnit R) (p : Short.Taylor.Entire α) :
    Twice Ω (extension hc p) :=
  ⟨_,_,fun z _ n => ⟨lifted hc p n z,lifted hc p.derived n z⟩⟩

theorem poleTwice {μ : Nat → R} (p : ∀ z,Ω z → Pole.Regular μ ξ z) :
    Twice Ω (Pole.value μ ξ) := by
  refine ⟨fun z => real (-1)*Pole.squareValue μ ξ z,fun z => real (-1)*(real (-2)*Pole.cubeValue μ ξ z)+real 0*Pole.squareValue μ ξ z,?_⟩
  intro z h n
  have k := p _ h
  have g : Analytic n (Pole.squareValue μ ξ) (fun z => real (-2)*Pole.cubeValue μ ξ z) z :=
    ⟨k.der2,(Germ.const _).mul (k.germ3 n),(k.germs n).2⟩
  exact ⟨⟨k.der1,(Germ.const _).mul g.primal,(k.germs n).1⟩,(Analytic.const _).mul g⟩

#print axioms poleTwice

end Prism

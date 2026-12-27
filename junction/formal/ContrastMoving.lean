import ContrastSecant
import DiskInv
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

def Across (A:Nat → R → R) (f:R → R) : Prop :=
  ∀ {x:R}{F:Nat → R},0≤x → (∀i,0≤F i) → Lim F x → Lim (fun i=>A i (F i)) (f x)

theorem limInv (l:Lim F a) (p:0<a) : Lim (fun i=>(F i)⁻¹) a⁻¹ :=
  l.apply l (DiskProof.Cont.real.inv p)

theorem limNeg (l:Lim F a) : Lim (fun i=> -F i) (-a) :=
  ((Lim.const (0:R)).sub l).congr (by intro;grind) (by grind)

theorem squeezeLim (l:Lim F x) (h:Lim G x) (b:Late (fun i=>F i≤U i ∧ U i≤G i)) :
    Lim U x := by
  intro d p
  apply ((l _ p).and ((h _ p).and b)).imp
  intro i e
  unfold DiskProof.Close at *
  grind

theorem moving (hc:CompleteUnit R) (p:Pure X₀) (u:∀ n,Pure (U₀ n))
    (v:∀ x,0<x → Lim (fun i=>U₀ i 0 x) (X₀ 0 x)) (j:Nat) :
    Across (fun i=>U₀ i j) (X₀ j) := by
  intro x F xp fp l ε ep
  have ex : ∀ a:R,0<a → ∃ d,0<d ∧ 11*d<a := by
    intro a h
    have := Reflect.divSolve (show (0:R)<12 by grind) a
    exact ⟨a/12,by grind⟩
  obtain ⟨d,dp,dl⟩ := ex ε ep
  obtain ⟨b,bp,bq⟩ := closeD (p.1 j) xp dp
  obtain ⟨a,ap,al⟩ := ex b bp
  have A := bq (x+a) (by grind) (by grind) (by grind)
  have B := bq (x+2*a) (by grind) (by grind) (by grind)
  have t {x:R} (l:0<x) := fixedTrend hc p u v j l
  apply ((l a ap).and (((t (x:=x+a) (by grind)) d dp).and
    ((t (x:=x+2*a) (by grind)) d dp))).imp
  intro i e
  unfold DiskProof.Close at *
  have g := (u i).increasing hc j (fp i) (y:=x+a) (by grind)
  have c := ((u i).sec hc j (fp i) (y:=x+a) (by grind)).2
  have f := ((u i).sec hc j (x:=x+a) (by grind) (y:=x+2*a) (by grind)).1
  have := mul_le_mul_of_nonneg_right (show x+a-F i≤2*a by grind)
    ((u i).nn (j+1) (x+a) (by grind))
  grind
end Contrast

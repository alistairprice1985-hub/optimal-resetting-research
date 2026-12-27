import SemigroupGenerator

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem Acts.strong (a : Acts c b d e r W U V) : Strong c b d e U := by
  obtain ⟨_,k⟩ := a 0
  exact regularStep k

theorem Acts.derivative (a : Acts c b d e r W U V) (b₀ : Strong c b d e V)
    (D₀ : Frame c b d e r W) (N: Ultra R) : Derivative D₀ N U V := by
  have u := a.strong.reg D₀.comp
  have v := b₀.reg D₀.comp
  obtain ⟨B,l,k⟩ := boundedTree v
  intro ε i
  obtain ⟨η,p,m⟩ := splitTol i (show (0:R)<4 by grind)
  obtain ⟨C,j,y⟩ := initialMotion D₀ b₀ p
  obtain ⟨δ,w,s₀⟩ := splitTol p j
  have q₀ := mul_nonneg D₀.charge (le_of_lt l)
  obtain ⟨τ,o₁,o₂⟩ := splitTol p (show 0<2*r*B+1 by grind)
  refine ⟨δ,w,?_⟩
  intro t x z
  have s := tickLim D₀.comp N (le_of_lt x)
  refine limitClose (X₁:=fun h => D₀.seq U h (tick h t))
    (Y₁:=fun h => mix ((tick h t:R)*h) U V) (D₀.flowLim N t u)
    ?_ (s.mul (Lim.const N ε)) ?_
  · intro q
    simp only [Spot.mixAt]
    exact (Lim.const N _).add (s.mul (Lim.const N _))
  have ht : N.ev (fun h => h≤τ) := N.small _ ⟨τ,o₁,fun _ _ th => th⟩
  apply expand (both ht (D₀.event N (p:=Clock d r) (fun _ h => h)))
  intro h d₀
  obtain ⟨hh,cl⟩ := d₀
  have ts := (tickAt D₀.comp cl.pos (le_of_lt x)).1
  have step : ∀ n:Nat, (n:R)*h≤t →
      Close c b d e (3*η) (D₀.seq V h n) (D₀.seq V h 0) := by
    intro n nn
    rw [D₀.start]
    have := mul_le_mul_of_nonneg_left (le_trans nn z) (le_of_lt j)
    exact (y h cl n).weaken (by grind)
  have hi : 3*η+2*r*B*h≤ε := by
    have := mul_le_mul_of_nonneg_left hh (show 0≤2*r*B+1 by grind)
    have := cl.pos
    grind
  have err := derivativeSum (D₀.walk _ u _ cl) (D₀.walk _ v _ cl) cl (le_of_lt l)
    (by rw [D₀.start];exact k) (by rw [D₀.start,D₀.start];exact a) step hi _ ts
  rw [D₀.start,D₀.start] at err
  exact err

#print axioms Acts.derivative
end Stopped

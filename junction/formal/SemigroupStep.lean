import SemigroupSites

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

theorem raisePiece (p : Poisson L s ρ f F g) (t:R) :
    Poisson L t ρ (pair (t-s) f F) F g := by
  refine ⟨p.length,p.floor,p.position,?_⟩
  have eq : (fun x => ρ x*(t*F x-pair (t-s) f F x))=
      (fun x => ρ x*(s*F x-f x)) := by funext x;unfold pair;grind
  rw [eq]
  exact p.slope

theorem raiseEq (p : Equation c b d e s W U V H) (t:R) :
    Equation c b d e t W (mix (t-s) U V) V H :=
  ⟨raisePiece p.trunk t,raisePiece p.bridge t,raisePiece p.back t,raisePiece p.side t,
   p.joined,p.target,p.reflecting⟩

theorem crossSource (a₀ : 0<s) (b₀ : 0<t) (r₀ : 0≤r)
    (u₀ : -(B+α+β)≤u-v ∧ u-v≤B+α+β)
    (x₀ : -α≤X-x ∧ X-x≤α) (y₀ : -β≤Y-y ∧ Y-y≤β)
    (l₀ : -L≤x-Y ∧ x-Y≤L) (m₀ : -M≤X-y ∧ X-y≤M)
    (fund : s*L+t*M+2*r*(α+β)=(s+t)*B) :
    -((s+t+r)*B)≤((s-r)*x+r*u+(s+t+r-s)*X)+
       (-1)*((t-r)*y+r*v+(s+t+r-t)*Y) ∧
    ((s-r)*x+r*u+(s+t+r-s)*X)+
       (-1)*((t-r)*y+r*v+(s+t+r-t)*Y)≤(s+t+r)*B := by
  have := mul_le_mul_of_nonneg_left u₀.1 r₀
  have := mul_le_mul_of_nonneg_left u₀.2 r₀
  have := mul_le_mul_of_nonneg_left x₀.1 r₀
  have := mul_le_mul_of_nonneg_left x₀.2 r₀
  have := mul_le_mul_of_nonneg_left y₀.1 r₀
  have := mul_le_mul_of_nonneg_left y₀.2 r₀
  have := mul_le_mul_of_nonneg_left l₀.1 (le_of_lt a₀)
  have := mul_le_mul_of_nonneg_left l₀.2 (le_of_lt a₀)
  have := mul_le_mul_of_nonneg_left m₀.1 (le_of_lt b₀)
  have := mul_le_mul_of_nonneg_left m₀.2 (le_of_lt b₀)
  grind

theorem crossStep (p : Equation c b d e s W (feed s r U) V H)
    (q : Equation c b d e t W (feed t r J) T Z) (hc : CompleteUnit R)
    (a₀ : 0<s) (b₀ : 0<t) (r₀ : 0≤r) (d₀ : 0≤d)
    (p₁ : Close c b d e α V U) (q₁ : Close c b d e β T J)
    (l₀ : Close c b d e L U T) (m₀ : Close c b d e M V J)
    (cut : L≤B ∨ M≤B) (np : 0≤α) (nq : 0≤β) (nn : 0≤B)
    (fund : s*L+t*M+2*r*(α+β)=(s+t)*B) : Close c b d e B V T := by
  have d₁ : Close c b d e (B+α+β) U J := by
    rcases cut with i|i
    · exact (l₀.chain q₁).weaken (by grind)
    exact (p₁.flip.chain m₀).weaken (by grind)
  have a := d₁ (.back 0 ⟨le_refl _,d₀⟩)
  apply closed
  apply sizeMajor (combine (raiseEq p (s+t+r)) (raiseEq q (s+t+r)) hc (-1)) hc (by grind) nn
  apply ofSpot
  intro o
  rw [o.mixAt,o.mixAt,o.mixAt,o.feedAt,o.feedAt]
  exact crossSource a₀ b₀ r₀ a (p₁ o) (q₁ o) (l₀ o) (m₀ o) fund

end Stopped

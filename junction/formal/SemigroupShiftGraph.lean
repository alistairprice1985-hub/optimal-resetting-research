import SemigroupFeller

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

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

theorem EdgeC.affine (p:EdgeC L f) (q:EdgeC L g) (x:R) : EdgeC L (pair x f g) := by
  intro u z ε i
  have k : 0<1+x^2+2 := by have:=sq_nonneg (a:=x);grind
  obtain ⟨δ,w,m⟩:=splitTol i k
  obtain ⟨a,j,r₁⟩:=p u z δ w
  obtain ⟨b,h,r₂⟩:=q u z δ w
  obtain ⟨d,t,v,y⟩:=smaller j h
  refine ⟨d,t,?_⟩
  intro s l u₁ u₂
  have :=r₁ s l (by grind) (by grind)
  have v:=r₂ s l (by grind) (by grind)
  have a₀:=sq_nonneg (a:=x-1)
  have b₀:=sq_nonneg (a:=x+1)
  have c₀:=sq_nonneg (a:=x)
  have n : 0≤1+x^2+x := by grind
  have j₁ : 0≤1+x^2-x := by grind
  have :=mul_le_mul_of_nonneg_left v.1 n
  have :=mul_le_mul_of_nonneg_left v.2 n
  have :=mul_le_mul_of_nonneg_left v.1 j₁
  have :=mul_le_mul_of_nonneg_left v.2 j₁
  unfold pair
  grind (ematch:=0)

theorem CGraph.affine (p:CGraph c b d e U) (q:CGraph c b d e V) (x:R) :
    CGraph c b d e (mix x U V) := by
  obtain ⟨a₁,b₁,c₁,d₁,e₁,f₁,g₁⟩:=graphIff.mp p
  obtain ⟨a₂,b₂,c₂,d₂,e₂,f₂,g₂⟩:=graphIff.mp q
  apply graphIff.mpr
  refine ⟨a₁.affine a₂ x,b₁.affine b₂ x,c₁.affine c₂ x,d₁.affine d₂ x,?_⟩
  dsimp only [mix,pair]
  grind

theorem C₀.sameCenter (p:C₀ c b d e U) : center U=U := by
  unfold center;rw [p.tip];cases U
  unfold mix
  congr 1 <;>funext x <;>unfold pair <;>grind

namespace Feller
variable (p:Feller c b d e r W S₁) (q:Feller c b d e r W S₂)
include p
theorem shift (i:CGraph c b d e U) (j:CGraph c b d e V)
    (a:GenAtZero c b d e S₁ U V) (l:0<ε) :
    thin (fun h => ∀ s:R,0≤s →
      Close c b d e (h*ε) (S₁ (s+h) U) (mix h (S₁ s U) (S₁ s V))) := by
  obtain ⟨δ,z,k⟩:=a ε l
  refine ⟨δ,z,?_⟩
  intro h y m s u o
  rw [show s+h=h+s by grind,p.compose _ _ (le_of_lt y) u _ i o,
    ←p.linear _ u _ _ i j h o]
  exact p.contract s u _ _ (p.preserves _ (le_of_lt y) _ i) (i.affine j h) _ (k h y m) o

theorem actsAt (i:CGraph c b d e U) (j:CGraph c b d e V)
    (a:GenAtZero c b d e S₁ U V) (l:0≤s) :
    GenAtZero c b d e S₁ (S₁ s U) (S₁ s V) := by
  intro ε t
  obtain ⟨δ,k,u⟩:=p.shift i j a t
  refine ⟨δ,k,?_⟩
  intro h y m o
  rw [←p.compose s h l (le_of_lt y) _ i o]
  exact u h y m s l o

include q
theorem transfer (i:CGraph c b d e U) (j:CGraph c b d e V)
    (a:GenAtZero c b d e S₁ U V) : GenAtZero c b d e S₂ U V :=
  (q.generator _ _ i j).mpr ((p.generator _ _ i j).mp a)
end Feller

end Stopped


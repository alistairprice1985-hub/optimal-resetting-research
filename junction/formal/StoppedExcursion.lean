import StoppedStride
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}

variable {N : Ultra R}


def center (U : Arbor.Tree R) := mix (-(U.trunk 0)) U (unit R)
def Approach (c b d e : R) (U : Arbor.Tree R) :=
  ∀ ε,0<ε → ∃ T H J, Shape c b d e T H J ∧ Size c b d e ε (mix (-1) T (center U))

def swing (P Q : Nat → Arbor.Tree R) (h ε C B : R) :=
  ∀ i j,i≤j →
    let z:=ε+C*duration h i j+B*(site Q i-site Q j)
    site P i-z≤site P j ∧ site P j≤site P i+z

theorem excursions (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (t : Track c b d e h⁻¹ r W V₀) (v : Clock d r h)
    (w : Q 0=unit R) (z : -B≤a ∧ a≤B) (l : 0≤x)
    (k : Stride V₀ C h)
    (m : Size c b d e x (mix (-1) (V₀ 0) (mix (-a) (P 0) (Q 0)))) :
    swing P Q h (2*x) C B := by
  intro i j r₀
  have u:=t.near (p.mixIn q v.hc (-a)) v l m
  have t₀ (n) : site (fun n => mix (-a) (P n) (Q n)) n = site P n+(-a)*site Q n:=rfl
  have y:=u i
  have y':=u j
  rw [t₀] at y y'
  have d₀:=q.down v w i j r₀
  have d₁ : 0≤site Q i-site Q j:=by grind
  have :=mul_le_mul_of_nonneg_right z.1 d₁
  have :=mul_le_mul_of_nonneg_right z.2 d₁
  have :=k i j r₀
  dsimp only
  grind (ematch := 0)

theorem Frame.motion (D₀ : Frame c b d e r W) (p : RegTree c b d e U)
    (q : Approach c b d e U) (a : Size c b d e B U) (i : 0<x) :
    ∃ C,0≤C ∧ ∀ h,Clock d r h → swing (D₀.seq U h) (D₀.seq (unit R) h) h x C B := by
  obtain ⟨y,z,f⟩:=splitTol i (show (0:R)<2 by grind)
  obtain ⟨T,H,J,m,t⟩:=q y z
  obtain ⟨C,k,w⟩:=m.moves D₀
  refine ⟨C,k,?_⟩
  intro h v
  rw [←f]
  apply excursions (D₀.walk _ p h v) (D₀.walk _ (unitReg _ _ _ _) h v)
    (D₀.walk _ (m.reg D₀.comp).1 h v) v (D₀.start _ _)
    (a.t 0 ⟨le_refl _,D₀.net.lengths.1⟩) (le_of_lt z) (w h v)
  rw [D₀.start,D₀.start,D₀.start]
  exact t
#print axioms Frame.motion

end Stopped

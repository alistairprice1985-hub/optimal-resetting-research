import FixedLocalZero
import DepthQuadratic

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}
open Prism.JunctionLink Arbor

def DeepZero (mode : Boundary.Design R) (hc : CompleteUnit R) (b c X K Z B t x y : R)
    (qs : List R) :=
  ∃ w v : R → R, mode.accepts w ∧ mode.accepts v ∧
    ∃ g : Medium flat w v b c X X K,
      (∀ r,0<r → physicalMean g hc 0 < physicalMean g hc r) ∧
      (∀ r,x<r → r<y → Floor Z B (physicalMean g hc) r (r∈qs)) ∧
      Depth.Control Z B t x y qs (physicalMean g hc)

theorem zeroRegionDepth (hc : CompleteUnit R)
    (kp : 1≤K) (i : 0<b) (j : 0<c) (unit : b+c=1) (xp : 0<x)
    (A : ShortArm G₀ κ₁ X B K e₀ mode) (D : ShortArm G₀ κ₂ X B K e₀ mode)
    (p₀ : Deck (2*n) (64*z) p) (l₀ : Deck (2*n) (64*z) l)
    (small : 10^96*X < (b*c)^4) (large : 1≤K*X) (price : K*(b*c)^2≤10^42*B)
    (pos : 0<B) (km : 1≤2*κ₁) (kn : 1≤2*κ₂)
    (zp : 0<Z) (zq : Z≤1) (scale : 10^14*e₀=X)
    (high : ∀ r x,0<r → 1≤x → 1≤e₀*x → B*r=x^2-1 → B≤Z*M₀ r)
    (means : ∀ r,0≤r → Mean flat (A.speed p) (D.speed l) b c X X r (M₀ r))
    {qs : List R} (floor : ∀ r,x<r → r<y → Floor Z B M₀ r (Marks d t n τ r))
    (w : ∀ r,r∈qs ↔ Marks d t n τ r)
    (ctrl : Depth.Control Z B t x y qs M₀) : DeepZero mode hc b c X K Z B t x y qs := by
  have s₁:=A.seg p p₀
  have s₂:=D.seg l l₀
  let g : Medium flat (A.speed p) (D.speed l) b c X X K :=
    ⟨⟨uniform R,s₁.speed,s₂.speed⟩,⟨fun _ _ => kp,s₁.upper,s₂.upper⟩,
      le_of_lt i,j,unit,le_of_lt s₁.len,le_of_lt s₂.len⟩
  refine ⟨_,_,A.member p p₀,D.member l l₀,g,?_,?_,?_⟩
  · have q:=canonical hc g
    obtain ⟨left,right⟩:=rivalStart hc g s₁.len i small large price pos
      (A.solver p p₀) (D.solver l l₀) A.ep scale
    intro r hr
    have z:=mul_pos pos hr
    obtain ⟨a,s,m⟩:=DiskProof.positiveRoot hc (show 0<B*r+1 by grind)
    have one:1≤a:=by
      by_cases t:a≤1
      · have:=mul_le_mul_of_nonneg_left t (le_of_lt s);grind
      grind
    have eq:B*r=a^2-1:=by grind
    by_cases t:e₀*a≤1
    · exact right r hr (localLoad A km p₀ pos hr one t eq) (localLoad D kn l₀ pos hr one t eq)
    apply upperWins zp zq pos left
    rw [←(q.spatial _ (le_of_lt hr) _).mp (means _ (le_of_lt hr))]
    exact high _ a hr one (by grind) eq
  · intro r u v
    have p:=le_of_lt (lt_trans xp u)
    have h:=((canonical hc g).spatial _ p _).mp (means r p)
    unfold Floor
    rw [←h,w r]
    exact floor r u v
  intro r u v
  have p:=le_of_lt (lt_trans xp u)
  have h:=((canonical hc g).spatial _ p _).mp (means r p)
  rw [←h]
  exact ctrl r u v

#print axioms zeroRegionDepth

end Optical.Taper.Fixed


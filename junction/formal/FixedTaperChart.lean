import FixedTaperTable

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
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

theorem shiftIdentity (o : Axis d y x) (lo : 1≤a) (r g : R) (P F V A : R → R) :
    x*factor a d y=x+a-1 ∧
    a*g*((1+r*P y)-1)=factor a d y*(r*offset a g d P y) ∧
    base x (a*reset r (F y)) (reset r (A y)) =
      factor a d y*base x (reset r 0) (reset r (mixed a d F A y)) ∧
    g*reset r (V y)-g=factor a d y*(r*suffix a g d V y) := by
  have z := o.turn
  have p := o.range
  have j : x*factor a d y=x+a-1 := by unfold factor;grind (ematch := 0)
  have h : inverse a d y*factor a d y=1 :=
    Field.inv_mul_cancel (by intro i;rw [i] at j;grind (ematch := 0))
  have t : (x-1)*passage d y=1 := by
    have l : 1-skew d y≠0 := by
      intro i
      rw [show skew d y=1 by grind (ematch := 0)] at z;grind (ematch := 0)
    have :=Field.mul_inv_cancel l
    unfold passage;grind (ematch := 0)
  refine ⟨j,?_,?_,?_⟩
  · unfold offset;grind (ematch := 0)
  · unfold base reset mixed;grind (ematch := 0)
  unfold reset suffix;grind (ematch := 0)

theorem swapReset (rev : Bool) (r x y : R) :
    first rev (reset r x) (reset r y)=reset r (first rev x y) ∧
    last rev (reset r x) (reset r y)=reset r (last rev x y) := by
  cases rev <;> exact ⟨rfl,rfl⟩

variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.chart (hc : CompleteUnit R)
    (p : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : ∀ x,Inside 1 x → J₀.w x=1)
    (rad : 0≤δ) (sm : 4*δ*(n:R)≤1) :
    ∃ P s v z α,FieldData (band d₀ n) δ n P s v z b α h ∧
      Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P s v z := by
  have w := u₀.shrink rad sm
  have k := u₀.bp
  rcases u₀.cases with ⟨rfl,rfl,rfl,_⟩ | ⟨eq,low,small⟩
  · obtain ⟨P,f,v,z,α,m,u⟩ := raw hc w p k i
    refine ⟨P,f,v,z,α,m,?_⟩
    intro y j
    obtain ⟨l,r,e,r₀,u₁,u₂⟩ := u y j
    obtain ⟨_,_,h₁,h₂,_⟩:=pathEst p k (w.nn j)
    refine ⟨balanced false h₁ h₂ u₁ u₂ (le_refl _) zero_le_one (le_refl _),1,?_⟩
    dsimp only [active,passive,first,last]
    rw [l,r,e,r₀]
    unfold reset;grind (ematch := 0)
  obtain ⟨w',_,price⟩:=u₀.budget
  have z₀:=u₀.skewBook eq low price rad sm
  have h₀:=u₀.fine eq low price rad sm
  obtain ⟨P,f,v,z,α,m,u⟩:=raw hc h₀ p k i
  obtain ⟨j,l⟩:=firstBook rev m.middle m.suffix
  have a₀:=weighted z₀ w.cap price u₀.sum u₀.gp small m.bp m.small m.offset j l m.cross m.pos
  refine ⟨_,_,_,_,_,a₀,?_⟩
  intro y hy
  have o:=insideAxis w.left (u₀.bandIn hy)
  obtain ⟨v₀,r,e,r₀,u₁,u₂⟩ := u y hy
  obtain ⟨_,_,h₁,h₂,_⟩:=pathEst p k (w.nn hy)
  refine ⟨balanced rev h₁ h₂ u₁ u₂ u₀.aBounds.1 (le_of_lt u₀.gp) u₀.unit,
    factor a d y,?_⟩
  dsimp only [active,passive]
  rw [v₀,r,e,r₀,(swapReset rev _ _ _).1,(swapReset rev _ _ _).2]
  exact shiftIdentity o u₀.aBounds.1 _ g P
    (fun x=>first rev (f x) (v x)) (fun x=>last rev (f x) (v x)) z

#print axioms Setup.chart
end Optical.Taper.Fixed

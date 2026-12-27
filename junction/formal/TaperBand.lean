import TaperPatch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

/-- The four path coefficients in the physical and interpolation variables. -/
def Aligned (b c d t : R) (n : Nat) (C S Y : R → R → R) (P s V a : R → R) :=
  ∀ y,band d n y →
    let r := rate t d y
    C r 1=1+r*P y ∧ S r 1=reset r (s y) ∧
    vertical b c C Y r=reset r (V y) ∧ joint b c S Y r=reset r (a y)

theorem align (hc : CompleteUnit R) (w : Window (band d n) δ n D d t h)
    (p : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : 0<b) (u : ∀ x,Inside 1 x → J₀.w x=1) :
    ∃ P s v a α,FieldData (band d n) δ n P s v a b α h ∧
      Aligned b c d t n C₀ S₀ Y₀ P s v a := by
  obtain ⟨P,s,v,a,α,h₀,l⟩:=field hc w.rateBound (fun _ j => w.nn j) (by have :=w.cap;grind)
    p i u
  refine ⟨P,s,v,a,α,h₀,?_⟩
  intro y z
  have k:=p.last
  obtain ⟨g,j,r,t₀⟩:=l _ z
  refine ⟨g,j,?_,?_⟩
  · unfold vertical reset
    rw [r,show c*(1+rate t d y*v y)*c⁻¹=(c*c⁻¹)*(1+rate t d y*v y) by grind,
      Field.mul_inv_cancel (by grind),Semiring.one_mul]
  unfold joint reset
  rw [t₀,show b*c*(1+rate t d y*a y)*(b*c)⁻¹=(b*c*(b*c)⁻¹)*(1+rate t d y*a y) by grind,
    Field.mul_inv_cancel (show b*c≠0 by have :=mul_pos i k;grind),Semiring.one_mul]

theorem middleBound (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (w : Window (band d n) δ n D d t h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀) (u : band d n y) :
    vertical b c C₀ Y₀ (rate t d y)≤2 := by
  rw [(a y u).2.2.1]
  have h₀:=(w.rateBound.mul m.suffix).bound u
  have := w.cap
  unfold reset;grind

theorem scaleAt (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : 0<b) (dp : 0<d)
    (g : 0<B) (en : B*t*d^2=1) (u : band d n y) :
    0<bottom y (axis d y) (S₀ (rate t d y) 1) (joint b c S₀ Y₀ (rate t d y)) := by
  have o:=insideAxis dp u
  have h₀:=o.positive en g
  obtain ⟨_,_,k,_,m⟩:=pathEst path i (le_of_lt h₀)
  exact bottomPos u.1 o.range (by grind) (by grind)

#print axioms align

end Optical.Taper

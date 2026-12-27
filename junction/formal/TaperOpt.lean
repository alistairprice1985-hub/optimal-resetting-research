import TaperBand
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

def margin (b c d t : R) (n : Nat) (C S Y : R → R → R) (P s V a : R → R)
    (H : (Nat → R) → R → R) (G : R → R) (p : Nat → R) (y : R) :=
  ideal d b t P s V a y+adjust b c d t n C S Y H G p y+read p (2*n) y

theorem marginEq (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (w : Window (band d n) δ n D d t h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (en : B*t*d^2=1) (g : 0<B)
    (z : Measured b c B C₀ S₀ Y₀ (A₁ p) A₂ M₀) (u : band d n y) :
    let r := rate t d y
    r*(b*M₀ r-B)=bottom y (axis d y) (S₀ r 1) (joint b c S₀ Y₀ r)*
      margin b c d t n C₀ S₀ Y₀ P s₀ V A₀ A₁ A₂ p y := by
  have o:=insideAxis w.left u
  obtain ⟨i,j,v,k⟩:=a _ u
  have l:=z.clock _ (w.nn u)
  rw [i] at l
  have e := scaleAt path m.bp w.left g en u
  unfold margin adjust
  exact ledger (P:=P y) (I:=initial d b t P s₀ V A₀ y)
    o.turn en (o.eq en) (by rw [k,j,v];rfl)
    (by rw [k,j];exact m.idealEq w u) e (by
      rw [l];grind (ematch := 0)) (read p (2*n) y)

def Marks (d t : R) (n : Nat) (τ : Nat → R) (r : R) :=
  ∃ i,i<n ∧ r=rate t d (τ i)

def Floor (b B : R) (M : R → R) (r : R) (z : Prop) :=
  B≤b*M r ∧ (B=b*M r ↔ z)

theorem convertMargin (hr : 0<r) (ha : 0<a) (h : r*(b*M₀ r-B)=a*x)
    (p : 0≤x) (z : Prop) (eq : x=0 ↔ z) :
    Floor b B M₀ r z := by
  constructor
  · apply (mul_le_mul_iff_of_pos_left hr).mp
    have :=mul_nonneg (le_of_lt ha) p;grind
  constructor
  · intro l; apply eq.mp
    apply le_antisymm _ p
    apply (mul_le_mul_iff_of_pos_left ha).mp
    rw [←h,←l];grind
  intro u
  have l:=eq.mpr u
  rw [l] at h
  exact le_antisymm ((mul_le_mul_iff_of_pos_left hr).mp (by grind))
    ((mul_le_mul_iff_of_pos_left hr).mp (by grind))

#print axioms marginEq

end Optical.Taper

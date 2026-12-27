import TaperStream
import TaperLedger
import VolPath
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

open Short.Vol Short.Taylor
variable {J : Kernel L} {U : R → R → R}
theorem smear (j : J.I.good f) (e : Below L f (mono i)) (l : L≤1) :
    Below L (J.I.T f) (mono i) := by
  have a := J.I.compare j (J.I.poly i) (t:=1)
    (fun y w => show f y≤scale 1 (mono i) y by unfold scale;have := e y w; grind)
  intro y w
  have v:=a y w
  unfold scale at v
  have b:= J.powers i y w
  have c:= (J.I.nn (J.I.poly i) (powerNN L i)) y w
  have t:=mul_nonneg (cast_nn (R:=R) i) c
  have r:=mul_le_mul_of_nonneg_left (le_trans w.2 l) (High.pow_nn w.1 i)
  rw [Semiring.natCast_succ] at b
  unfold mono at *
  rw [Semiring.pow_succ] at b
  grind

theorem unitCap (e : ∀ y,Inside L y → J.w y=1) (l : L≤1) (i m : Nat) :
    Below L (iter J.op (mono i) m) (mono i) := by
  induction m with
  | zero => exact fun _ _ => le_refl _
  | succ m ih =>
    have h:=J.closed (admissible (J.op.poly i) m)
    have k : Below L (wt J.w (iter J.op (mono i) m)) (mono i) := by
      intro y w
      unfold wt
      rw [e y w,Semiring.one_mul];exact ih _ w
    exact smear (J:=J) (J.I.maps h) (smear (J:=J) h k l) l

structure From (S : R → Prop) (δ : R) (n : Nat) (f g : R → R) (B a : R) : Prop where
  noneg : 0≤a
  small : a≤1
  tail : ∃ q,Book S δ n q 2 ∧ ∀ y,S y → g y=B*(1+f y*(a+f y*q y))

theorem fromLeg (hc : CompleteUnit R) (h : Book S δ n f A) (low : ∀ y,S y → 0≤f y)
    (s : 2*A≤1) {V : R → R → R} (v : Solves J.op (mono i) U) (c₀ : Solves J.op (mono 0) V)
    (j : Leg x B (coeff J.op (mono i) x)) (hx : Inside L x) (bp : 0<B)
    (z : ∀ y,Inside L y → J.w y=1) (l : L≤1) :
    ∃ a,x^2≤6*a ∧ From S δ n f (fun y => U (f y) x) B a := by
  let p := coeff J.op (mono i) x
  have u (m : Nat) : p m≤B := by
    rw [←j.base]
    exact unitCap z l i m x hx
  have id:=v.represent hc c₀ hx
  obtain ⟨a,a₀⟩:=splitBy bp (p 1)
  have e : B*a=p 1 := a₀
  have g : p 0=B :=j.base
  have b:=j.slope
  change x^2*p 0≤6*p 1 at b
  rw [g,←e] at b
  obtain ⟨G,w,t⟩:=splitTwice hc h low s j.toEntire u id
  obtain ⟨q,c,r⟩:=normalize w bp
  refine ⟨a,(mul_le_mul_iff_of_pos_left bp).mp (by grind),?_,?_,q,c,?_⟩
  · exact (mul_le_mul_iff_of_pos_left bp).mp (by have k : 0≤p 1:=j.nn 1;grind)
  · exact (mul_le_mul_iff_of_pos_left bp).mp (by have := u 1;grind)
  intro y hy
  have o : U (f y) x=p 0+f y*(p 1+f y*G y) := t y hy
  have := r y
  grind

end Optical.Taper

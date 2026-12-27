import VariationBase
import RegReciprocal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
def osc (X Y : Nat→R→R) (i : Nat) (x : R) :=
  X (i+1) x*(Y (i+1) x)⁻¹*Y i x-X i x

def gain (Y : Nat→R→R) (i : Nat) (x : R) :=
  Y i x*Y (i+2) x*(Y (i+1) x)⁻¹*(Y (i+1) x)⁻¹

structure Smooth (X Y : Nat→R→R) : Prop where
  num : ∀ i,D (X i) (X (i+1))
  den : ∀ i,D (Y i) (Y (i+1))
  pos : ∀ i x,0≤x → 0<Y i x

theorem Series.smooth (h : Series a c b X Y) (o : Data a c b v A C B f)
    (hc : CompleteUnit R) : Smooth X Y := by
  obtain ⟨U,V,p,q,rfl⟩ := h.src
  exact ⟨fun i=>(derive hc (entire o.ea i) (p i) (p (i+1))).sub
    (derive hc (entire o.ec i) (q i) (q (i+1))),
    fun i=>derive hc (entire o.eb i) (h.den i) (h.den (i+1)),
    fun i x hx=>lt_of_lt_of_le (iterate o.bp i 0) ((h.den i).low hx)⟩

theorem Series.origin (h : Series a c b X Y) (o : Data a c b v A C B f)
    (i : Nat) : X i 0=v i*Y i 0 := by
  obtain ⟨U,V,p,q,rfl⟩ := h.src
  dsimp only
  rw [(p i).zero (entire o.ea i),(q i).zero (entire o.ec i),(h.den i).zero (entire o.eb i)]
  exact o.expanded i 0

theorem Series.sign (h : Series a c b X Y) (o : Data a c b v A C B f)
    (i : Nat) (g : v (i+1)≤v i) :
    osc X Y i 0≤0 := by
  have k := (h.den (i+1)).low (r:=0) (le_refl _)
  have l := (h.den i).low (r:=0) (le_refl _)
  have d := lt_of_lt_of_le (iterate o.bp (i+1) 0) k
  have b := lt_of_lt_of_le (iterate o.bp i 0) l
  have := mul_le_mul_of_nonneg_right g (le_of_lt b)
  rw [osc,h.origin o (i+1),h.origin o i,Semiring.mul_assoc (v (i+1)) (Y (i+1) 0),
    Field.mul_inv_cancel (by grind)]
  grind

theorem Smooth.grow (s : Smooth X Y) (i : Nat) (hx : 0≤x) : 0<gain Y i x :=
  mul_pos (mul_pos (mul_pos (s.pos i x hx) (s.pos (i+2) x hx))
    (inv_pos_iff.mpr (s.pos _ x hx))) (inv_pos_iff.mpr (s.pos _ x hx))

theorem Smooth.rate (s : Smooth X Y) (i : Nat) :
    D (osc X Y i) (fun x=>gain Y i x*osc X Y (i+1) x) := by
  have r := RI.reciprocalD (s.den (i+1)) (s.pos (i+1))
  apply ((((s.num (i+1)).mul r).mul (s.den i)).sub (s.num i)).eq
  intro x hx
  have h := Field.mul_inv_cancel (show Y (i+1) x≠0 by have := s.pos (i+1) x hx;grind)
  have k := Field.mul_inv_cancel (show Y (i+1+1) x≠0 by have := s.pos (i+1+1) x hx;grind)
  unfold gain osc
  rw [show i+2=i+1+1 by rfl]
  grind

end Variation

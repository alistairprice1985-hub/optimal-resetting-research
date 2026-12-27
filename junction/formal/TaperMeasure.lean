import TaperGrow
import OpticMass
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
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {P T V W : R → Jet R} {σ : Density 1 f}

def vertical (b c : R) (C Y : R → R → R) (r : R) := C r b*Y r c*c⁻¹
def joint (b c : R) (S Y : R → R → R) (r : R) := S r b*Y r c*(b*c)⁻¹

theorem verticalEq (p : 0<c) (b r : R) (C Y : R → R → R) :
    c*vertical b c C Y r=C r b*Y r c := by
  have := Field.mul_inv_cancel (show c≠0 by grind)
  unfold vertical
  rw [show c*(C r b*Y r c*c⁻¹)=(C r b*Y r c)*(c*c⁻¹) by grind,this,Semiring.mul_one]

theorem jointEq (p : 0<c) (q : 0<b) (r : R) (S Y : R → R → R) :
    b*c*joint b c S Y r=S r b*Y r c := by
  have := Field.mul_inv_cancel (show b*c≠0 by have :=mul_pos q p;grind)
  unfold joint
  rw [show b*c*(S r b*Y r c*(b*c)⁻¹)=(S r b*Y r c)*(b*c*(b*c)⁻¹) by grind,this,Semiring.mul_one]

theorem pathEst (p : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (hb : 0<b) (hr : 0≤r) :
    1≤C₀ r 1 ∧ r^2+24≤24*C₀ r 1 ∧ 1≤S₀ r 1 ∧ 1≤vertical b c C₀ Y₀ r ∧
    12+r≤12*joint b c S₀ Y₀ r := by
  obtain ⟨i,j,k,l,m⟩:=pathDown p hr
  refine ⟨i,j,k,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_left p.last).mp
    rw [Semiring.mul_one,verticalEq p.last];exact l
  apply (mul_le_mul_iff_of_pos_left (mul_pos hb p.last)).mp
  rw [show b*c*(12*joint b c S₀ Y₀ r)=12*(b*c*joint b c S₀ Y₀ r) by grind,
    jointEq p.last hb]
  exact m

/-- Spatial relation before dividing by the rate, to retain the exact scale. -/
structure Measured (b c B : R) (C S Y : R → R → R) (H₁ H₂ M : R → R) : Prop where
  left : ∀ r,0≤r → 0≤H₁ r
  right : ∀ r,0≤r → 0≤H₂ r
  origin : B<b*M 0
  clock : ∀ r,0≤r → b*r*M r=b*(C r 1-1)+
    poly (S r 1) (vertical b c C Y r) (joint b c S Y r) (H₁ r) (H₂ r)

theorem readMean (j : 0<c) (i : 0<b) (z : Matches b c C₀ S₀ Y₀ P T V W)
    (hr : 0≤r) (X Y : R → Jet R) :
    b*r*Short.val (Short.profile P T V W X Y) r=b*(C₀ r 1-1)+
      poly (S₀ r 1) (vertical b c C₀ Y₀ r) (joint b c S₀ Y₀ r) (b*(r*(X r).v)) (b*c*(r*(Y r).v)) := by
  have e:=z.bvTarget hr X Y
  have a:=verticalEq j b r C₀ Y₀
  have q:=jointEq j i r S₀ Y₀
  have h:=congrArg (fun t => b*t) e
  have l:=congrArg (fun t => b*r*(Y r).v*t) a
  have k:=congrArg (fun t => b*r*(Y r).v*r*(X r).v*t) q
  dsimp only at h l k
  unfold poly
  grind

#print axioms pathEst
#print axioms readMean

end Optical.Taper

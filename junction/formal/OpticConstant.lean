import OpticContExp
import OpticConserve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Brouwer
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
variable {F : (Nat → R) → Stage R} {m : Nat}
variable {a b : (Nat → R) → R} {f g : (Nat → R) → C R}
open Short.RI Short.Vol Correct.Barrier
variable {E F' G w : R → R} {K μ : R}
def terminalValue (E : R → R) (μ L : R) :=
  μ*(1-E (-2*μ*L))*(1+E (-2*μ*L))⁻¹
theorem terminalEq (p : Trace w L K r F' G) (e : Switch.BM.Exponential E)
    (h : 0≤μ) (i : ∀ t,0<t → t<L → w t*r=μ^2) :
    -G 0=terminalValue E μ L := by
  have hc := p.d.complete
  obtain ⟨_,m,k⟩ := p.edge.second
  have w0 := expInt hc e (Pr.affine hc L (-2*μ*L) (2*μ)) (by intro _ _;grind)
  have j := p.edge.first.scale hc μ
  have d := (w0.product (m.minus j hc) hc).plus (m.plus j hc) hc
  have q := backwards hc d (le_of_lt p.d.len) (by
    intro t v z
    have a := k t ⟨le_of_lt v,le_of_lt z⟩
    rw [show w t*(0+r*F' t)=w t*r*F' t by grind,i t v z] at a
    have g := mul_nonneg h (sq_nonneg
      (a:=E (-2*μ*L+2*μ*t)*(G t-μ*F' t)+(G t+μ*F' t)))
    simp only [flux,a];grind)
    (by rw [p.endpt,show -2*μ*L+2*μ*L=0 by grind,e.zero];grind)
  rw [p.origin,show -2*μ*L+2*μ*0= -2*μ*L by grind] at q
  have v : 0<1+E (-2*μ*L) := by have := e.pos (-2*μ*L);grind
  apply cancelRight v
  rw [terminalValue,Semiring.mul_assoc (a:=μ*(1-E (-2*μ*L))),Field.inv_mul_cancel (by grind)];grind
theorem terminalScalar (e : Switch.BM.Exponential E) (h : Scalar n A a) (μ : R) :
    Scalar n A (fun X => terminalValue E μ (a X)) := by
  have w := expScalar e ((Scalar.const (-2*μ)).mul h)
  refine ((Scalar.const μ).mul ((Scalar.const 1).sub w)).mul
    (((Scalar.const 1).add w).inv ?_)
  intro X i
  have := e.pos (-2*μ*a X)
  grind
#print axioms terminalEq
#print axioms terminalScalar
end Optical

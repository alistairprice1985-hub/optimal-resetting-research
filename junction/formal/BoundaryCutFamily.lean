import BoundaryCut
import BoundaryDesign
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

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

variable {χ : R → R → R} {A₀ : (Nat → R) → Prop} {W : (Nat → R) → R → R}

theorem Transition.stable (p : Transition χ) (j : 0<a)
    (g : UniformOn m A₀ X W) : UniformOn m A₀ X (fun u=>cut χ a (W u)) := by
  intro u h e b
  obtain ⟨d,l,f⟩:=g u h e b
  refine ⟨d,l,?_⟩
  intro v k r x i
  obtain ⟨s,t⟩:=f v k r x i
  obtain ⟨y,z⟩:=p.range _ j x
  have :=mul_le_mul_of_nonneg_right z (le_of_lt b)
  have :=mul_le_mul_of_nonneg_left s y
  have :=mul_le_mul_of_nonneg_left t y
  unfold cut;grind

theorem primitiveStable (hx : 0<X) (v : ∀u,A₀ u → Segment (W u) X K)
    (g : UniformOn m A₀ X W) : UniformOn m A₀ X (fun u=>I (W u)) := by
  intro u h e b
  obtain ⟨r,l,f⟩:=Lattice.shrink b X
  obtain ⟨d,j,q⟩:=g u h r l
  refine ⟨d,j,?_⟩
  intro t ht i x z
  have s:=(v u h).speed.variation
  have w:=(v t ht).speed.variation
  have hc:=(v u h).complete
  have p:=(Pr.primitive s hc).minus (Pr.primitive w hc) hc
  have y:=p.increment (x:= -r) (y:=r) hc (le_refl _) z.1 z.2
    (fun a j k=>q t ht i a ⟨j,le_trans k z.2⟩)
  rw [s.zero hc (le_of_lt hx),w.zero hc (le_of_lt hx)] at y
  have :=mul_le_mul_of_nonneg_left z.2 (le_of_lt l)
  have :=f _ l (le_refl _)
  grind (ematch := 0)

def Transition.design (p : Transition χ) : Design R where
  accepts w := ∃ a f, 0<a ∧ Polynomial f ∧ w=cut χ a f
  approximate := by
    intro X K e hc hx hk he m A W v s
    have t : 0<e/2:=by grind
    obtain ⟨a,h,f⟩:=Lattice.shrink t K
    obtain ⟨n,g⟩:=Bern.family hc hx hk t
    obtain ⟨q,_,z⟩:=g v s
    have r (u) (b:A u):=p.seg h (z u b).1
    refine ⟨_,primitiveStable hx r (p.stable h q),?_⟩
    intro u b
    refine ⟨r u b,⟨a,_,h,(z u b).2.1,rfl⟩,?_⟩
    intro x i
    have :=p.near h (z u b).1 (f a h (le_refl _)) x i
    have :=(z u b).2.2.2 x i
    grind (ematch := 0)

#print axioms Transition.design
end Boundary

end Optical.Taper

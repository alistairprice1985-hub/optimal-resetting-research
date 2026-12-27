import MeshJoint
import MeshScale
import SpecComplex
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Cells
open Bridge
variable {A B D : R} {P i j k m n : Nat} {μ ν : Nat → R}

theorem bigger (a : BlockCell x y A P) (h : 0≤A) (l : A≤B) :
    BlockCell x y B P := by
  obtain ⟨W,M,g,t,e,q⟩ := a.data
  refine ⟨a.len,a.mass,W,M,g,t,e,?_⟩
  rcases q with p|⟨X,u,j,p,b⟩
  · exact Or.inl p
  have d : A^2≤B^2 := by have := YLow.product h h l l; grind
  exact Or.inr ⟨X,u,j,p,le_trans b (mul_le_mul_of_nonneg_right d (by grind))⟩

structure Cover (μ : Nat → R) (k : Nat) : Prop where
  disc : Bridge.Discrete μ 12800
  cells : ∃ n : Nat, n≤k+16 ∧ ∀ (P : Nat), 0<P → ∀ i : Nat,
    ∃ m, Layout m 12800 P μ i (n*P)

theorem Cover.discrete (a : Cover μ k) (h : 12800≤A) : Bridge.Discrete μ A := by
  have t : 0≤μ 0 := by have := a.disc.gap; grind
  have sq := YLow.product (by grind : (0:R)≤12800) (by grind : (0:R)≤12800) h h
  have := mul_le_mul_of_nonneg_right sq t
  exact ⟨a.disc.mono,by have := a.disc.gap; grind,a.disc.escapes⟩

theorem Cover.blocks {q : Bridge.Model R} (u : Cover q.x.μ k) (v : Cover q.y.μ k)
    (h : 12800≤A) (l : 1+(k:R)≤D) : Bridge.Blocks q A D := by
  obtain ⟨i,e,r⟩ := u.cells
  obtain ⟨j,f,z⟩ := v.cells
  refine ⟨u.discrete h,v.discrete h,i+j,?_,?_⟩
  · have a := natCast_le_natCast_of_le (R:=R) _ _ e
    have b := natCast_le_natCast_of_le (R:=R) _ _ f
    rw [Semiring.natCast_add,show ((16:Nat):R)=16 from Semiring.natCast_eq_ofNat 16] at a b
    rw [Semiring.natCast_add]
    have := cast_nn (R:=R) k
    have := mul_le_mul_of_nonneg_right h (show 0≤D by grind)
    grind
  intro P p _ n m _ _
  obtain ⟨_,d⟩ := r P p n
  obtain ⟨_,t⟩ := z P p m
  have g := d.joined t
  rw [Nat.add_mul]
  exact ⟨_,fun y b => bigger (g.cover y b) (by grind) h,g.orthogonal⟩
end Cells

namespace Segment
variable (p : Segment w L K) {k : Nat}
theorem spectralCover (h : 1≤(12800:R)^2*p.poles 0) (l : Arbor.Allowed L K k) :
    Cells.Cover p.poles k := by
  obtain ⟨j,u,m⟩ := p.cover h l
  exact ⟨⟨fun _ _ b => p.polesMono b,h,p.escape⟩,j,u,fun P i n => p.layout (m P i) n⟩
#print axioms spectralCover
#print axioms Cells.Cover.blocks
end Segment

end Short.RI

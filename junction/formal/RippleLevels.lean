import RippleBands
import RipplePlan

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {D₀ : Nat → R} {v₀ : Nat → R → R} {hc : CompleteUnit R}
open Brouwer

open Robust

def edge (u : R) (D : Nat → R) (i : Nat) := u*(2*D i)

private theorem cross (x₀ : 0<ξ) (p : 0<B) (d : 0<D) (e : ξ^2=B*r) :
    (1<ξ*D → level B D<r) ∧ (ξ*D<1 → r<level B D) := by
  have a := level_eq p d
  have l := mul_pos p (psq d)
  have t := congrArg (fun z => z*D^2) e
  have q := mul_pos x₀ d
  constructor
  · intro h
    apply (mul_lt_mul_iff_of_pos_left l).mp
    have := mul_lt_mul_of_pos_left h q
    grind
  intro h
  apply (mul_lt_mul_iff_of_pos_left l).mp
  have := mul_lt_mul_of_pos_left h q
  grind

namespace Plan
variable (p : Plan M u B b α D₀ n k)
include p

theorem edgePos (i : Nat) : 0<edge u D₀ i :=
  mul_pos p.up (mul_pos (by grind) (p.pos i))

theorem lowerEdge (i : Nat) : 2*D₀ i<edge u D₀ i := by
  have := mul_lt_mul_of_pos_right p.big (show 0<2*D₀ i by have := p.pos i;grind)
  unfold edge;grind

theorem upperEdge (i : Nat) : edge u D₀ (i+1)<2*D₀ i := by
  have h := mul_lt_mul_of_pos_left p.big p.up
  have := mul_lt_mul_of_pos_right h (p.pos (i+1))
  unfold edge;rw [p.step i];grind

theorem cover (l : i≤k) : level B (2*D₀ i)≤α := by
  have j : 0<2*D₀ i := by have := p.pos i;grind
  have d := p.descend l
  have h := le_of_lt (p.pos k)
  have q := mul_le_mul_of_nonneg_left (product h h d d) (le_of_lt (mul_pos p.bp p.ap))
  have := p.stop
  have := level_eq p.bp j
  apply (mul_le_mul_iff_of_pos_left (mul_pos p.bp (psq j))).mp
  grind

theorem bands : Bands (edge u D₀) B k := by
  refine ⟨p.bp,p.edgePos,fun i => lt_trans (p.upperEdge i) (p.lowerEdge i),?_⟩
  intro i l
  have h := level_lt p.bp (show 0<2*D₀ i by have := p.pos i;grind) (p.lowerEdge i)
  have := p.cover l
  have := p.tiny;grind

theorem chartQuiet (y : Robust.Quiet (edge u D₀) B k θ r) (h : 0<ξ) (e : ξ^2=B*r) :
    Ripple.Quiet u D₀ θ k (2*ξ) := by
  intro i l
  by_cases j : u*(2*ξ*D₀ i)≤1
  · exact Or.inr (Or.inl j)
  by_cases m : u≤2*ξ*D₀ i
  · exact Or.inr (Or.inr m)
  left
  apply y i l
  constructor
  · apply (cross h p.bp (p.edgePos i) e).1
    unfold edge;grind
  apply (cross h p.bp (p.edgePos (i+1)) e).2
  apply (mul_lt_mul_iff_of_pos_left p.up).mp
  rw [p.step i] at m
  unfold edge;grind

theorem sample (hc : CompleteUnit R) (l : i<k) :
    ∃ r ξ, Within (edge u D₀) B i r ∧ 0<r ∧ r≤α ∧ 0<ξ ∧ ξ^2=B*r ∧
      2*ξ*D₀ i=1 ∧ 1≤α*(b*ξ) := by
  have j : 0<2*D₀ i := by have := p.pos i;grind
  let r := level B (2*D₀ i)
  have t : 0<r := level_pos p.bp j
  obtain ⟨ξ,h,e⟩ := DiskProof.positiveRoot hc (mul_pos p.bp t)
  have z : 2*ξ*D₀ i=1 := by
    have a := level_eq p.bp j
    have := mul_pos h j
    apply Bridge.sq_eq (by grind) zero_le_one
    have w := congrArg (fun x => x*(2*D₀ i)^2) e
    unfold r at w;grind
  have v := mul_le_mul_of_nonneg_left (p.descend (Nat.zero_le i)) (le_of_lt h)
  have w := mul_le_mul_of_nonneg_left p.start (le_of_lt h)
  exact ⟨r,ξ,⟨level_lt p.bp j (p.lowerEdge i),level_lt p.bp (p.edgePos _) (p.upperEdge i)⟩,
    t,p.cover (by omega),h,e,z,by grind⟩

end Plan
end Ripple


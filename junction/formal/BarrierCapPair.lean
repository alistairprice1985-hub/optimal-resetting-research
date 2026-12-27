import BarrierCapHit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {F G : Nat → R → R} {l : Nat → R}
structure Pair (F G : Nat → R → R) : Prop where
  data : ∀ i,∃ c,0<c ∧ Der (F i) (fun t=> -c*F (i+1) t) ∧ Der (G i) (fun t=> -c*G (i+1) t)
  pos : ∀ i x,0<x → 0≤G i x
  bound : ∀ i x,0<x → ∀ u : R,u=1 ∨ u= -1 → u*F i x≤G i x

theorem Pair.down (p : Pair F G) (hc : CompleteUnit R) (i : Nat) (l : 0<x) (j : x≤y) :
    G i y≤G i x := by
  obtain ⟨c,t,_,h⟩ := p.data i
  apply h.decreases hc l j
  intro t h _
  have := mul_nonneg (le_of_lt (show 0<c by assumption)) (p.pos (i+1) t (lt_trans l h))
  grind

theorem Pair.rolle (p : Pair F G) (hc : CompleteUnit R) : Rolle F n b := by
  intro i _ x y l h _ v w
  obtain ⟨c,t,d,_⟩ := p.data i
  obtain ⟨z,j,k,e⟩ := d.rolle hc l h v w
  have a := congrArg (fun x=>c⁻¹*x) e
  have := Field.inv_mul_cancel (show c≠0 by grind)
  exact ⟨z,j,k,by grind⟩

theorem Pair.shift (p : Pair F G) :
    Pair (fun j=>F (j+1)) (fun j=>G (j+1)) :=
  ⟨fun i=>p.data (i+1),fun i=>p.pos (i+1),fun i=>p.bound (i+1)⟩

open Arbor
def residual (m : Nat→R→R) (M : R) (i : Nat) (x : R) := m i x-M*Moments.hit m i x
def envelope (m : Nat→R→R) (M : R) (i : Nat) (x : R) := m i x+M*Moments.hit m i x

variable {W : Arbor.Tree R}
theorem curve (hc : CompleteUnit R) (p : Arbor.Family c b d e W) (l : 0≤d)
    (mp : 0<M) : Pair (residual p.moment M) (envelope p.moment M) := by
  have y (i : Nat) (x : R) (hx : 0<x) : 0≤p.moment i x :=
    ((p.series _ hx).nn hc hx (i+1)).2.2.1 _ ⟨le_refl _,l⟩
  constructor
  · intro i
    have a := p.ladder hc (i+1) i (by omega)
    have b := (Der.const M).mul (ladderHit (p.ladder hc (i+1)) i (by omega))
    refine ⟨_,cast_pos i,(a.sub b).eq ?_,(a.add b).eq ?_⟩
    · intro x;unfold residual;grind
    · intro x;unfold envelope;grind
  · intro i x hx
    have := y i x hx
    have := mul_nonneg (le_of_lt mp) (hitNN hc l p i hx)
    unfold envelope;grind
  intro i x hx u w
  have := y i x hx
  have := mul_nonneg (le_of_lt mp) (hitNN hc l p i hx)
  unfold envelope residual;rcases w with w|w <;> rw [w] <;> grind

theorem increases (hc : CompleteUnit R) (p : Arbor.Family c b d e W) (l : 0≤d)
    (i : 0<x) (j : x≤y) : x*p.moment 0 x≤y*p.moment 0 y := by
  have g := ladderHit (p.ladder hc 1) 0 (by omega)
  have h : Moments.hit p.moment 0 y≤Moments.hit p.moment 0 x := by
    apply g.decreases hc i j
    intro z a _
    have := hitNN hc l p 1 (lt_trans i a)
    rw [Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  change 1-y*p.moment 0 y≤1-x*p.moment 0 x at h
  grind
end BarrierCap

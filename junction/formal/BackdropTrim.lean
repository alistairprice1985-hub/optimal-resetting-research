import BackdropFast
import BackdropWide
import PrismDivision
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}

variable {S M : Table R}

theorem trimCharge (p : Pool μ ω s K U) (h : Channel (skip μ n) (skip ω n) s K V)
    (j : Mid F s x e y) (m : Mid G s a b c)
    (i : op F (full F G μ ω) (real s)=real z)
    (l : Window t s A u)
    (d : Controlled (F.atPoint u) A x e y (u-real s))
    (k : Size A 9 b (G.d u)) (q : Size A 9 c (G.dd u)) :
    mag (op F (full F G (skip μ n) (skip ω n)) u)≤A^100*z := by
  have r := l.ref
  have b₀ := l.budget
  have o : 0≤s := by grind
  have nn := baseNN p o j m i
  have g : ∀ k,Moments.partialSum (charge (skip μ n) (skip ω n) s x e y) k≤z-(x*c+2*e*b) := by
    intro k
    have v := baseBound p o j m i (n+k)
    refine le_trans (tailsLe (charge μ ω s x e y) ?_ n k) (by grind)
    intro j'
    have := mul_nonneg j.a j.c
    have := sq_nonneg (a:=e-x*(μ j'+s)⁻¹)
    exact mul_nonneg (p.mid j') (by grind)
  have a₀ := mixtureBound h l d g
  have v := (firstBound d k q).weaken (by grind) (show 18≤86 by omega) (le_refl _)
    (by have := mul_nonneg j.a m.c; have := mul_nonneg j.b m.b; grind)
  have z₀ := mul_le_mul_of_nonneg_right
    (High.pow_mono (show 1≤A by grind) (show 86≤100 by omega)) nn
  rw [separate]
  exact le_trans (magAdd _ _) (by unfold Size at v a₀; grind)

theorem stripped (p : Pool μ ω s K U) (z : PairData F G T P K t s) (b : 0≤s)
    (hs : ∀ x,0<x → S 0 x=(T (K⁻¹*x)).S.v)
    (hm : ∀ x,0<x → M 0 x=K⁻¹*((P (K⁻¹*x)).v+(T (K⁻¹*x)).S.v*(U (K⁻¹*x)).v))
    (js : ∀ n,Moments.Ladder S n) (jm : ∀ n,Moments.Ladder M n)
    (h : 0<K) (n : Nat) (l : 0<x) :
    op F (full F G (skip μ n) (skip ω n)) (real x)=
      real (Witness.operator S (clean S M (chunk μ ω n)) x) := by
  have a := p.rest b h n
  refine realOp (fun _ _ => z.fg _) (fun u i =>
    (z.fg _).full (z.gg _) (a.res (u:=real u) (Or.inl i)))
    (fun _ j => by rw [hs _ j,z.fa _ j]) ?_ (js 2)
    (Witness.diffLadder (jm 2) (Witness.multiply (js 2) (chunkLadder p.pos n 2))) l
  intro t i
  change G.val (real t)+F.val (real t)*Pole.value (skip μ n) (Pole.residues (skip ω n))
    (real t)=real (M 0 t-Moments.convolution S (chunk μ ω n) 0 t)
  rw [Witness.convZero,hs _ i,hm _ i,z.fa _ i,z.ga _ i,p.strip b i]
  apply Bridge.ext <;> simp <;> grind
#print axioms trimCharge
end Backdrop
end Prism

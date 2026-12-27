import BackdropSlow
import BackdropCosts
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

theorem pressure (p : Pool μ ω s K U) (h : 1024000*s=1) (j : Mid F s x e y)
    (k : Mid G s a b c) (i : op F (full F G μ ω) (real s)=real z)
    (v : 1≤x) (g : e≤1) (l : ∀ i,i<n → μ i≤32*s) :
    ∀ d,0≤chunk μ ω n d s ∧ s^d*chunk μ ω n d s≤z := by
  have t : 0<s := by grind
  have q := baseBound p (le_of_lt t) j k i n
  have a : chunk μ ω n 0 s≤Moments.partialSum (charge μ ω s x e y) n := by
    rw [chunkZero]
    apply Count.sum_mono
    intro i m
    have b : 0<μ i+s := by have := p.pos i; grind
    have f : 2≤(μ i+s)⁻¹ := by
      have := mul_le_mul_of_nonneg_right (show 2*(μ i+s)≤1 by have := l i m; grind)
        (le_of_lt (inv_pos_iff.mpr b))
      rw [Semiring.mul_assoc,Field.mul_inv_cancel (by grind)] at this
      grind
    have := mul_le_mul_of_nonneg_left f (le_of_lt (show 0<x by grind))
    have := square (show 0<x*(μ i+s)⁻¹-e by grind)
    have := sq_nonneg (a:=x*(μ i+s)⁻¹-e-1)
    have := mul_nonneg j.a j.c
    have b' : 1≤2*(e-x*(μ i+s)⁻¹)^2+x*y := by grind
    have o := mul_le_mul_of_nonneg_left b' (p.mid i)
    rw [Semiring.mul_one] at o
    exact o
  intro d
  have := mul_nonneg j.a k.c
  have := mul_nonneg j.b k.b
  obtain ⟨x₁,x₂⟩ := chunkCost p t n d
  exact ⟨x₁,by grind⟩

theorem slopeBounds (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (z : PairData F G T P K t s) (j : Mid F s x w y) : 1≤x ∧ w≤1 := by
  have r := p₀.path
  have v : 0<s := by grind
  have k : 0<K := by grind
  have i := inv_pos_iff.mpr k
  have p := r.sin hc r.density
  obtain ⟨_,_,H⟩ := regPair hc r.length r.density
  have g := H.sin.entire (endpoint r.length)
  have d := rayAxis hc g p (le_of_lt i) (le_of_lt v)
  have e : ∀ x,0<x → F.val (real x)=(ray hc g K⁻¹).val (real x) := by
    intro t ht; rw [z.fa t ht,(rayAxis hc g p (le_of_lt i) (le_of_lt ht)).1]
  have n := (realRestriction (f:=F.val) (df:=F.d) (fun _ _ => (z.fg _).one)).1
  have l := (realRestriction (f:=(ray hc g K⁻¹).val) (df:=(ray hc g K⁻¹).d)
    (fun _ _ => (rayGood hc g K⁻¹ _).one)).1
  have m := n.unique l (fun _ t => by rw [e _ t]) v
  have q := congrArg C.re ((e s v).trans d.1)
  rw [j.grad,d.2.1,realRe,realRe] at m
  rw [j.val,realRe,realRe] at q
  have a := Field.mul_inv_cancel (show K≠0 by grind)
  have o := (r.localData hc (le_refl _) p₀.solution.1.ceiling.1
    (le_of_lt (mul_pos i v)) (by rw [show 2*K*(K⁻¹*s)=2*(K*K⁻¹)*s by grind,a]; grind)).2
  obtain ⟨l,_,_,u⟩ := YLow.segmentBounds o
  have := mul_le_mul_of_nonneg_left u (le_of_lt i)
  rw [Semiring.mul_one,←show K*K⁻¹=K⁻¹*K by grind] at this
  grind
#print axioms pressure
end Backdrop
end Prism

import BridgeKernel
import BridgeFamily
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

theorem Absolute.drop (h : Absolute f) (n : Nat) : Absolute (fun i => f (n+i)) := by
  induction n with
  | zero => simpa only [Nat.zero_add] using h
  | succ n ih =>
    obtain ⟨B,k⟩ := ih
    refine ⟨B,?_⟩
    intro m
    have j := k (m+1)
    rw [Count.sum_head] at j
    have := magNN (f (n+0))
    rw [show (fun i => mag (f (n+1+i)))=(fun i => mag (f (n+(i+1)))) by
      funext i; rw [show n+1+i=n+(i+1) by omega]]
    grind

namespace Pole
variable {μ : Nat → R}
theorem Regular.drop (p : Regular μ f u) (n : Nat) :
    Regular (fun i => μ (n+i)) (fun i => f (n+i)) u := by
  obtain ⟨d,b,k⟩ := p.gap
  exact ⟨p.hc,⟨d,b,fun i => k (n+i)⟩,p.abs.drop n⟩

noncomputable def tail (μ : Nat → R) (f : Nat → C R) (n : Nat) :=
  value (fun i => μ (n+i)) (fun i => f (n+i))

theorem Regular.recurrence (p : Regular μ f u) (n : Nat) :
    (real (μ n)+u)*(tail μ f n u-tail μ f (n+1) u)=f n := by
  have j := (p.drop n).sum1.tail
  have e : tail μ f n u-terms μ f u n=tail μ f (n+1) u := by
    apply Summed.unique _ (p.drop (n+1)).sum1
    apply j.eq
    intro i
    unfold terms
    dsimp only
    rw [show n+(i+1)=n+1+i by omega]
  rw [←e,show ∀ a b c : C R, a*(b-(b-c))=c*a by intro a b c; apply ext <;> simp <;> grind]
  exact times (p.pos n) _

theorem gapSlit (h : ∀ i, 0<μ i) (z : Slit u) :
    ∀ i, 0<mag (real (μ i)+u) := by
  intro i
  have v := coordinates (real (μ i)+u)
  simp only [addRe,realRe,addIm,realIm] at v
  have := h i
  unfold Slit at z
  grind

theorem gapRound (l : ∀ j, n≤j → 100*t^2<μ j)
    (p : 0<t) (q : round t u) : Gap (fun i => μ (n+i)) u (t^2) := by
  have s := square p
  refine ⟨s,?_⟩
  intro i
  have b := l (n+i) (by omega)
  have := (magShift (show 0≤μ (n+i) by grind) u).1
  unfold round at q
  grind
#print axioms Regular.recurrence
end Pole

end Bridge

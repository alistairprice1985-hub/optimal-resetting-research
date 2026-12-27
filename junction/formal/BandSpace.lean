import CrTransfer
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}

structure Space (l : Law T R (fun _ => True)) (X : T → R) : Prop where
  unit : ∀ t, Inside 1 (X t)
  inc : ∀ f, (∀ t s, X t ≤ X s → f t ≤ f s) → l.ok f
  bound : ∀ f, l.ok f → ∃ K, 0 < K ∧ ∀ t, -K ≤ f t ∧ f t ≤ K

theorem subOk (u : l.ok f) (v : l.ok g) : l.ok (fun t => f t-g t) := by
  rw [show (fun t => f t-g t)=(fun t => f t+(-1)*g t) by funext t; grind]
  exact l.add _ _ u (l.mul _ _ (l.constant _) v)

theorem minus (u : l.ok f) (v : l.ok g) :
    l.I (fun t => f t-g t)=l.I f-l.I g := by
  rw [show (fun t => f t-g t)=(fun t => f t+(-1)*g t) by funext t; grind]
  rw [l.sum _ _ u (l.mul _ _ (l.constant _) v),l.factor _ _ v]
  grind

theorem lowInc (p : a ≤ b) (q : x ≤ y) : low a x ≤ low b y := by
  unfold low
  split <;> split <;> grind

namespace Space
variable (p : Space l X)
include p

theorem dec (v : ∀ t s, X t ≤ X s → f s ≤ f t) : l.ok f := by
  have g := p.inc (fun t => -f t) (by intro t s h; have := v t s h; grind)
  have z := l.mul _ _ (l.constant (-1)) g
  rwa [show (fun t => (-1)*(-f t))=f by funext t; grind] at z

theorem kernel (x : R) : l.ok (fun t => low x (X t)) :=
  p.inc _ (fun _ _ h => lowInc (le_refl _) h)

theorem imagePos (u : l.ok f) (v : ∀ t, 0 ≤ f t) :
    l.ok (fun t => l.I (fun s => low (X t) (X s)*f s)) := by
  apply p.inc
  intro t s h
  exact l.mono _ _ (l.mul _ _ (p.kernel _) u) (l.mul _ _ (p.kernel _) u)
    (fun i _ => mul_le_mul_of_nonneg_right (lowInc h (le_refl _)) (v i))

theorem image (u : l.ok f) : l.ok (fun t => l.I (fun s => low (X t) (X s)*f s)) := by
  obtain ⟨K,h,b⟩ := p.bound _ u
  have a := p.imagePos (l.add _ _ u (l.constant K)) (by intro t; have := b t; grind)
  have c := p.imagePos (l.constant K) (fun _ => le_of_lt h)
  have e (x : R) : l.I (fun s => low x (X s)*(f s+K))-
      l.I (fun s => low x (X s)*K)=l.I (fun s => low x (X s)*f s) := by
    rw [←minus (l.mul _ _ (p.kernel _) (l.add _ _ u (l.constant _)))
      (l.mul _ _ (p.kernel _) (l.constant _))]
    congr 1
    funext s
    grind
  have z := subOk a c
  simp only [e] at z
  exact z

end Space
#print axioms Space.image
end Band

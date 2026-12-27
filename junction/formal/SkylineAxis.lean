import SkylineDef
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
open Bridge DiskProof
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem flatAxis {α : Nat → R} (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (x : R) : (extension hc p (real x)).im=0 := by
  let F := fun i => real (α i)*pow (real x) i
  have a (n : Nat) : (total F n).im=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total]
      have z : (F n).im=0 := by unfold F; rw [realPower]; simp; grind
      simp only [addIm]; grind
  have b (e : R) (h : 0<e) :
      -e<(extension hc p (real x)).im ∧ (extension hc p (real x)).im<e := by
    obtain ⟨n,t⟩ := (represents hc p (real x)).limit _ h
    change mag (extension hc p (real x)-total F n)<e at t
    have l := (coordinates (extension hc p (real x)-total F n)).2
    rw [subIm,a n] at l; grind
  let y := (extension hc p (real x)).im
  by_cases j : 0<y
  · have := (b _ j).2; unfold y at *; grind
  by_cases i : 0< -y
  · have := (b _ i).1; unfold y at *; grind
  unfold y at *; grind

structure Line (U : R → Jet R) (f : Map R) : Prop extends Continuation U f where
  flat : ∀ x, (f (real x)).im=0

theorem Line.times (p : Line U p₁) (q : Line V s₁) :
    Line (fun x => YLow.times (U x) (V x)) (fun z => p₁ z*s₁ z) := by
  refine ⟨p.toContinuation.times q.toContinuation,?_⟩
  intro x; simp [p.flat,q.flat]; grind

theorem Frame.line (p : Frame L ρ T φ) (hc : CompleteUnit R) :
    ∃ f g : Map R, Line (fun t => (T t).C) f ∧ Line (fun t => (T t).S) g := by
  obtain ⟨_,_,q⟩ := regPair hc p.length p.density
  exact ⟨_,_,⟨lift hc (q.cos.entire (endpoint p.length)) (p.cos hc p.density),flatAxis hc _⟩,
    ⟨lift hc (q.sin.entire (endpoint p.length)) (p.sin hc p.density),flatAxis hc _⟩⟩

#print axioms Frame.line

end Prism

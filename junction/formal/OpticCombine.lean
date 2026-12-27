import OpticPoly
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def combine (p q : Nat → R) (c : R) := fun i => p i-c*q i
theorem stop.dropUp (e : stop (n+1) p) : stop n (drop p) :=
  fun i h => e (i+1) (by omega)
theorem stop.weaken (e : stop n p) : stop (n+1) p := fun i h => e i (by omega)
theorem stop.combo (a : stop n p) (b : stop n q) (c : R) : stop n (combine p q c) := by
  intro i h
  rw [combine,a i h,b i h];grind

theorem extensionP (e : stop n p) (z : C R) :
    cost p (n+1)=cost p n ∧ valP p (n+1) z=valP p n z := by
  induction n generalizing p with
  | zero =>
    simp only [cost,valP,e 0 (le_refl _),normPos (le_refl _)]
    constructor
    · grind
    apply Bridge.ext <;> simp <;> grind
  | succ n ih =>
    obtain ⟨a,b⟩ := ih e.dropUp
    rw [cost,valP,a,b]
    exact ⟨rfl,rfl⟩

theorem costCombine (p q : Nat → R) (c : R) (n : Nat) :
    cost (combine p q c) n≤cost p n+norm c*cost q n := by
  induction n generalizing p q with
  | zero => simp only [cost];grind
  | succ n ih =>
    have h := normSub (p 0) (c*q 0)
    rw [normMul] at h
    have i := ih (drop p) (drop q)
    rw [cost,cost,cost]
    change norm (p 0-c*q 0)+cost (combine (drop p) (drop q) c) n≤_
    grind

theorem valCombine (p q : Nat → R) (c : R) (n : Nat) (z : C R) :
    valP (combine p q c) n z=valP p n z-real c*valP q n z := by
  induction n generalizing p q with
  | zero => simp only [valP];apply Bridge.ext <;> simp <;> grind
  | succ n ih =>
    rw [valP,valP,valP]
    change real (p 0-c*q 0)+z*valP (combine (drop p) (drop q) c) n z=_
    rw [ih]
    apply Bridge.ext <;> simp <;> grind
#print axioms valCombine
end Optical

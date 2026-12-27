import BridgeAnalytic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f g df dg : Map R} {u : C R} {q : Model R} {M : R}

theorem Analytic.const (c : C R) : Analytic n (fun _ => c) (fun _ => real 0) u :=
  ⟨Deriv.const _,Germ.const _,Germ.const _⟩

theorem Analytic.id : Analytic n (fun z => z) (fun _ => real 1) u :=
  ⟨Deriv.id,Germ.const _,Germ.id⟩

theorem Analytic.mul (a : Analytic n f df u) (b : Analytic n g dg u) :
    Analytic n (fun z => f z*g z) (fun z => f z*dg z+df z*g z) u :=
  ⟨a.diff.mul b.diff,(a.primal.mul b.regular).add (a.regular.mul b.primal),
    a.primal.mul b.primal⟩

theorem Analytic.add (a : Analytic n f df u) (b : Analytic n g dg u) :
    Analytic n (fun z => f z+g z) (fun z => df z+dg z) u :=
  ⟨a.diff.add b.diff,a.regular.add b.regular,a.primal.add b.primal⟩

def Entire (f : Map R) := ∃ df, ∀ n z, Analytic n f df z

theorem Entire.const (c : C R) : Entire (fun _ => c) := ⟨_,fun _ _ => Analytic.const _⟩
theorem Entire.id : Entire (fun z : C R => z) := ⟨_,fun _ _ => Analytic.id⟩

theorem Entire.mul (a : Entire f) (b : Entire g) : Entire (fun z => f z*g z) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,k⟩ := b
  exact ⟨_,fun n z => (h n z).mul (k n z)⟩

theorem Entire.add (a : Entire f) (b : Entire g) : Entire (fun z => f z+g z) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,k⟩ := b
  exact ⟨_,fun n z => (h n z).add (k n z)⟩

theorem clearEntire (a : Arm R) (d : R) (n : Nat) : Entire (clear a d n) := by
  induction n with
  | zero => exact Entire.const (real 1)
  | succ n ih =>
    exact ih.mul (((Entire.const (real (a.μ n))).add Entire.id).mul
      (Entire.const (real ((a.μ n+d)⁻¹))))

theorem qEntire (a : Model R) (d : R) (n k : Nat) : Entire (Q a d n k) :=
  (clearEntire _ _ _).mul (clearEntire _ _ _)

def join (n : Nat) (f g : Nat → R) (i : Nat) := if i<n then f i else g (i-n)

theorem prodJoin (n k : Nat) (f g : Nat → R) :
    Count.prod (join n f g) (n+k) = Count.prod f n*Count.prod g k := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,Count.prod,Semiring.mul_one]
    have l : ∀ i, i ≤ n → Count.prod (join n f g) i=Count.prod f i := by
      intro i le
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Count.prod,Count.prod,ih (by omega)]
        simp [join,show i<n by omega]
    exact l _ (by omega)
  | succ k ih =>
    rw [← Nat.add_assoc,Count.prod,ih,Count.prod,Semiring.mul_assoc]
    simp [join,show ¬ n+k<n by omega]

variable [Euclidean R]

theorem distSquare (a : Arm R) (i : Nat) :
    dist a (C.mk x y*C.mk x y) i ^ 2 = (a.μ i+x^2-y^2)^2+(2*x*y)^2 := by
  unfold dist
  rw [magSq]
  simp
  grind

theorem Reference.comparison (h : Reference q r M) (ht : 0 < t)
    (eq : g ⟨x,y⟩ = Q q t n k (C.mk x y*C.mk x y)*Q q t n k (C.mk x y*C.mk x y)*f ⟨x,y⟩) :
    Comparison (sq f) (sq g) x y t (n+k) := by
  let z := C.mk x y*C.mk x y
  refine ⟨normNN _ _ _ _,join n q.x.μ q.y.μ,join n (dist q.x z) (dist q.y z),
    join n (parts q.x (t^2) z) (parts q.y (t^2) z),?_,?_,?_,?_⟩
  · intro i
    unfold join
    split
    · exact h.left.spectral.pole _
    exact h.right.spectral.pole _
  · intro i
    unfold join
    split
    · exact h.left.norm (square ht) _ _
    exact h.right.norm (square ht) _ _
  · intro i
    unfold join
    split <;> exact distSquare _ _
  change sqn (g ⟨x,y⟩) = _ * sqn (f ⟨x,y⟩)
  rw [eq,sqnMul,sqnMul,prodJoin,←magClear,←magClear,←magMul]
  have e : sqn (Q q t n k z) = mag (Q q t n k z)^2 := (magSq _).symm
  change sqn (Q q t n k z)*sqn (Q q t n k z)*_ = mag (Q q t n k z)^4*_
  rw [e]
  grind

#print axioms Reference.comparison

end Bridge

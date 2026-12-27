import CondenseBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω ν ψ β : Nat → R} {s K M δ x y a b X Y : R} {U V : R → YLow.Jet R}
  {A B D G Q P₀ S₀ V₀ W₀ : Map R} {n i j N k : Nat} {m F : Table R} {u z : C R}
open Backdrop
theorem joinSize (q : ∀ i,i<n → 0<μ i) (h : ∀ i,i<j → 0<β i) :
    ∀ i,i<n+j → 0<Bridge.join n μ β i := by
  intro i w
  unfold Bridge.join
  split
  · exact q i (by omega)
  exact h _ (by omega)

theorem joinHead (n : Nat) (μ β : Nat → R) (δ x : R) (i : Nat) (h : i≤n) :
    Tower.product (Bridge.join n μ β) δ i x=Tower.product μ δ i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Tower.product,Tower.product,ih (by omega),Bridge.join,if_pos (by omega)]

theorem joinValue (n j : Nat) (μ β : Nat → R) (δ x : R) :
    Tower.product (Bridge.join n μ β) δ (n+j) x=
      Tower.product μ δ n x * Tower.product β δ j x := by
  induction j with
  | zero =>
    rw [Nat.add_zero,joinHead _ _ _ _ _ _ (le_refl _),Tower.product];grind
  | succ j ih =>
    rw [←Nat.add_assoc,Tower.product,ih,Tower.product]
    rw [Bridge.join,if_neg (by omega),show n+j-n=j by omega]
    grind

theorem alikePoles (p : Pool ν ψ s K V) (hs : 0≤s) (e : ∀ x,Q (real x)=real (Tower.product β δ j x))
    (sg : (∀ i,i<k → 0≤Tower.product β δ j (-(ν i))*(B (real (-(ν i)))).re) ∨
       (∀ i,i<k → Tower.product β δ j (-(ν i))*(B (real (-(ν i)))).re≤0)) :
    Alike (fun i => ψ i*(Q (real (-(ν i)))*B (real (-(ν i)))).re) k := by
  rcases sg with sg|sg
  · left
    intro i h
    dsimp only
    rw [e,mulRe,realIm,realRe]
    exact mul_nonneg (p.weigh hs i) (by have := sg i h;grind)
  right
  intro i h
  dsimp only
  rw [e,mulRe,realIm,realRe]
  exact mul_nonpos_of_nonneg_of_nonpos (p.weigh hs i) (by have := sg i h;grind)

theorem align {q t x y z : R} {A B D : C R}
    (a : q*t=A.re+B.re*y) (b : real x*B*real y=D+real z) :
    q*x*t=(real x*A+D).re+z := by
  have i := congrArg C.re b
  simp only [mulRe,mulIm,addRe,realRe,realIm] at i ⊢
  have w := congrArg (fun v => x*v) a
  dsimp only at w
  grind
#print axioms joinValue
end Prism.Horizon

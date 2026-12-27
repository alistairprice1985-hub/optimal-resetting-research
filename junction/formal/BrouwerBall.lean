import BrouwerCube
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}


def Bounded (n : Nat) (A : (Nat → R) → Prop) :=
  ∃ c : R, 0<c ∧ ∀ X, A X → ∀ i, i<n → -c≤X i ∧ X i≤c

def stretch (n : Nat) (c : R) (X : Nat → R) (i : Nat) :=
  if i<n then c*(2*X i-1) else 0

/-- Every continuous endomap of a bounded retract has a fixed point.
The retraction only needs to be defined on supported vectors. -/
theorem retract (hc : CompleteUnit R) (bd : Bounded n A)
    (sup : ∀ X, A X → Supported n X)
    (proj : ContinuousOn n (Supported n) G)
    (inside : ∀ X, Supported n X → A (G X))
    (fix : ∀ X, A X → G X=X)
    (cont : ContinuousOn n A F) (maps : ∀ X, A X → A (F X)) :
    ∃ X, A X ∧ F X=X := by
  obtain ⟨c,_,v⟩ := bd
  let W := stretch n c
  have sc : ContinuousOn n (Box n) W := by
    apply ContinuousOn.of_coord
    intro i l; simp only [W,stretch,if_pos l]
    exact (Scalar.const _).mul (((Scalar.const _).mul (Scalar.coord _ l)).sub (Scalar.const _))
  have ss (X : Nat → R) : Supported n (W X) := by
    intro i h; simp [W,stretch,show ¬i<n by omega]
  have cb := cont.comp (proj.comp sc (fun X _ => ss X)) (fun X _ => inside (W X) (ss X))
  let H := fun X : Nat → R => fun i => W X i-F (G (W X)) i
  have ct : ContinuousOn n (Box n) H :=
    ContinuousOn.of_coord (fun i j => (sc.coord i j).sub (cb.coord i j))
  have b (X) := maps _ (inside (W X) (ss X)) -- projection of the stretched cube
  obtain ⟨X,_,w⟩ := miranda hc ct (by
    intro X _ i j r
    have y := (v _ (b X) i j).1
    simp only [H,W,stretch,if_pos j,r] at *
    grind (ematch := 0)) (by
    intro X _ i j r
    have y := (v _ (b X) i j).2
    simp only [H,W,stretch,if_pos j,r] at *
    grind (ematch := 0))
  have q : W X=F (G (W X)) := (ss X).ext (sup _ (b X)) (by
    intro i j; have t := w i j; unfold H at t; grind (ematch := 0))
  have y : A (W X) := q.symm ▸ b X
  rw [fix _ y] at q
  exact ⟨W X,y,q.symm⟩

def Ball (n : Nat) (V : (Nat → R) → R) (b : R) (X : Nat → R) :=
  Supported n X ∧ V X≤b

def Radial (n : Nat) (V : (Nat → R) → R) :=
  ∀ X, Supported n X → ∀ t : R, 0≤t → t≤1 → V (fun i => t*X i)≤t*V X

variable {V : (Nat → R) → R}

noncomputable def radial (V : (Nat → R) → R) (b : R) (X : Nat → R) (i : Nat) :=
  (b / top b (V X))*X i

theorem radial_cont (vb : Scalar n (Supported n) V) (p : 0<b) :
    ContinuousOn n (Supported n) (radial V b) := by
  apply ContinuousOn.of_coord; intro i j
  exact ((Scalar.const b).div ((Scalar.const b).topC vb)
    (by intro X _; unfold top; grind)).mul (Scalar.coord i j)

theorem radial_in (scale : Radial n V) (p : 0<b) (s : Supported n X) :
    Ball n V b (radial V b X) := by
  refine ⟨?_,?_⟩
  · intro i h; unfold radial; rw [s _ h,Semiring.mul_zero]
  have z : 0<top b (V X) := by unfold top; grind
  have y : b≤top b (V X) := by unfold top; grind
  have v : V X≤top b (V X) := by unfold top; grind
  let t := b/top b (V X)
  have q : t*top b (V X)=b := by
    unfold t; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (show top b (V X)≠0 by grind),Semiring.mul_one]
  have l : 0≤t := by apply (mul_le_mul_iff_of_pos_right z).mp; grind
  have u : t≤1 := by apply (mul_le_mul_iff_of_pos_right z).mp; grind
  exact le_trans (scale X s t l u) (by have := mul_le_mul_of_nonneg_left v l; grind)

theorem radial_fix (p : 0<b) (h : Ball n V b X) : radial V b X=X := by
  have t : top b (V X)=b := by have := h.2; unfold top; grind
  funext i; unfold radial
  rw [t,Field.div_eq_mul_inv,Field.mul_inv_cancel (show b≠0 by grind),Semiring.one_mul]

/-- In particular V may be a norm, a nonnegative quadratic form, or
a maximum of two such functions. No strict convexity is needed. -/
theorem ball (hc : CompleteUnit R) (p : 0<b) (vb : Scalar n (Supported n) V)
    (scale : Radial n V) (bd : Bounded n (Ball n V b))
    (cont : ContinuousOn n (Ball n V b) F) (maps : ∀ X, Ball n V b X → Ball n V b (F X)) :
    ∃ X, Ball n V b X ∧ F X=X :=
  retract hc bd (fun _ h => h.1) (radial_cont vb p)
    (fun _ h => radial_in scale p h) (fun _ h => radial_fix p h) cont maps

#print axioms ball
end Brouwer

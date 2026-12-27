import TaperBook
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

theorem triangle (a b : R) : norm (a+b)≤norm a+norm b := by
  have := normSides a
  have := normSides b
  exact normOf (by grind) (by grind)

theorem minus (a : R) : norm (-a)=norm a := by
  by_cases i : 0≤a
  · rw [normPos i,normNeg (by grind)];grind
  rw [normPos (by grind : 0≤ -a),normNeg (by grind : a≤0)]

theorem plus (i : a≤b) (j : c≤d) : a+c≤b+d := by grind

theorem plus0 (i : 0≤b) (j : 0≤d) : 0≤b+d := by grind

theorem Book.add (p : Book S δ n f A) (q : Book S δ n g B) :
    Book S δ n (fun y => f y+g y) (A+B) := by
  induction n generalizing f g A B with
  | zero =>
    exact ⟨plus0 p.nn q.nn,fun y w => le_trans (triangle _ _) (plus (p.val w) (q.val w))⟩
  | succ n ih =>
    refine ⟨⟨plus0 p.nn q.nn,fun y w => le_trans (triangle _ _)
      (plus (p.val w) (q.val w))⟩,?_⟩
    intro x hx i
    obtain ⟨u,k,j⟩:=p.2 x hx i
    obtain ⟨v,l,o⟩:=q.2 x hx i
    refine ⟨_,?_,(ih j o).mono ?_⟩
    · intro y w; have := k y w; have := l y w; grind
    have := triangle (f x) (g x)
    grind

theorem Book.sub (p : Book S δ n f A) (q : Book S δ n g B) :
    Book S δ n (fun y => f y-g y) (A+B) := by
  have v := p.add (q.scale (-1))
  rw [minus,normPos (show (0:R)≤1 by grind),Semiring.one_mul] at v
  exact v.congr (by intro y _; grind)

theorem Book.mul (p : Book S δ n f A) (q : Book S δ n g B) :
    Book S δ n (fun y => f y*g y) (A*B) := by
  have b : 0≤A*B ∧ ∀ y,S y → norm (f y*g y)≤A*B := by
    refine ⟨mul_nonneg p.nn q.nn,?_⟩
    intro y w
    rw [normMul]
    exact mulWeak (normNN _) (normNN _) (p.val w) (q.val w)
  induction n generalizing f g A B with
  | zero => exact b
  | succ n ih =>
    refine ⟨b,?_⟩
    intro x hx i
    obtain ⟨u,k,j⟩:=p.2 x hx i
    obtain ⟨v,l,o⟩:=q.2 x hx i
    have e : Book S δ n (fun y => u y*g y) ((A-norm (f x))*B) := by
      refine ih j q.less ⟨mul_nonneg j.nn q.nn,?_⟩
      intro y w;rw [normMul]
      exact mulWeak (normNN _) (normNN _) (j.val w) (q.val w)
    refine ⟨_,?_,(e.add (o.scale (f x))).mono ?_⟩
    · intro y w; have := k y w; have := l y w;grind
    rw [normMul];grind

theorem Book.bound (p : Book S δ n f A) (hy : S y) : -A≤f y ∧ f y≤A := by
  have := p.val hy
  have := normSides (f y)
  grind

end Optical.Taper

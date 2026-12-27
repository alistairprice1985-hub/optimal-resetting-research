import OpticPoly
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

/-- A simultaneous bound on values and all successive remainders.
    Taking a divided difference spends the absolute node value. -/
def Book (S : R → Prop) (δ : R) : Nat → (R → R) → R → Prop
  | 0,f,A => 0≤A ∧ ∀ y,S y → norm (f y)≤A
  | n+1,f,A => (0≤A ∧ ∀ y,S y → norm (f y)≤A) ∧
      ∀ x,S x → norm x≤δ → ∃ g : R → R,
        (∀ y,S y → f y=f x+(y-x)*g y) ∧ Book S δ n g (A-norm (f x))

theorem Book.box (p : Book S δ n f A) : 0≤A ∧ ∀ y,S y → norm (f y)≤A := by
  cases n with
  | zero => exact p
  | succ => exact p.1

theorem Book.val (p : Book S δ n f A) (hy : S y) : norm (f y)≤A := p.box.2 y hy
theorem Book.nn (p : Book S δ n f A) : 0≤A := p.box.1

theorem Book.mono (p : Book S δ n f A) (h : A≤B) : Book S δ n f B := by
  have v : 0≤B ∧ ∀ y,S y → norm (f y)≤B :=
    ⟨le_trans p.nn h,fun _ hy => le_trans (p.val hy) h⟩
  induction n generalizing f A B with
  | zero => exact v
  | succ n ih =>
    refine ⟨v,?_⟩
    intro x hx i
    obtain ⟨g,o,r⟩:=p.2 x hx i
    refine ⟨g,o,ih r (by grind) ⟨?_,?_⟩⟩
    · have := r.nn;grind
    intro y w
    have := r.val w;grind

theorem Book.less (p : Book S δ (n+1) f A) : Book S δ n f A := by
  induction n generalizing f A with
  | zero => exact p.1
  | succ n ih =>
    refine ⟨p.1,?_⟩
    intro x hx i
    obtain ⟨g,o,r⟩:=p.2 x hx i
    exact ⟨g,o,ih r⟩

theorem Book.congr (p : Book S δ n f A) (h : ∀ y,S y → f y=g y) : Book S δ n g A := by
  have v : 0≤A ∧ ∀ y,S y → norm (g y)≤A :=
    ⟨p.nn,fun y hy => by rw [←h y hy];exact p.val hy⟩
  cases n with
  | zero => exact v
  | succ n =>
    refine ⟨v,?_⟩
    intro x hx i
    obtain ⟨u,o,r⟩:=p.2 x hx i
    rw [←h x hx]
    exact ⟨u,fun y w => (h y w).symm.trans (o y w),r⟩

theorem bookZero (n : Nat) : Book S δ n (fun _ => (0:R)) 0 := by
  have e : norm (0:R)=0 := normPos (le_refl _)
  have v : 0≤(0:R) ∧ ∀ y,S y → norm (0:R)≤0 := ⟨le_refl _,by grind⟩
  induction n with
  | zero => exact v
  | succ n ih =>
    refine ⟨v,fun x hx i => ⟨fun _ => 0,fun y w => ?_,?_⟩⟩
    · exact (show (0:R)=0+(y-x)*(fun _ : R => (0:R)) y by grind)
    · rw [e,show (0:R)-0=0 by grind];exact ih

theorem Book.const (h : norm a≤A) : Book S δ n (fun _ => a) A := by
  have v : 0≤A ∧ ∀ y,S y → norm a≤A := ⟨le_trans (normNN a) h,fun _ _ => h⟩
  cases n with
  | zero => exact v
  | succ n =>
    exact ⟨v,fun _ _ _ => ⟨fun _ => 0,by intros;grind,(bookZero n).mono (by grind)⟩⟩

theorem Book.scale (p : Book S δ n f A) (b : R) : Book S δ n (fun y => b*f y) (norm b*A) := by
  induction n generalizing f A with
  | zero =>
    refine ⟨mul_nonneg (normNN _) p.nn,?_⟩
    intro y hy
    rw [normMul];exact mul_le_mul_of_nonneg_left (p.val hy) (normNN _)
  | succ n ih =>
    refine ⟨⟨mul_nonneg (normNN _) p.nn,?_⟩,?_⟩
    · intro y hy
      rw [normMul];exact mul_le_mul_of_nonneg_left (p.val hy) (normNN _)
    intro x hx i
    obtain ⟨q,h,r⟩:=p.2 x hx i
    refine ⟨_,?_,(ih r).mono ?_⟩
    · intro y w; have := h y w;grind
    rw [normMul];grind

end Optical.Taper

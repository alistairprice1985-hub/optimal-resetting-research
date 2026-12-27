import TransientExpectation
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}

def Supported (n : Nat) (X : Nat → R) := ∀ i, n≤i → X i=0

def Near (n : Nat) (d : R) (X Y : Nat → R) :=
  ∀ i, i<n → -d≤X i-Y i ∧ X i-Y i≤d

def Scalar (n : Nat) (A : (Nat → R) → Prop) (f : (Nat → R) → R) :=
  ∀ X, A X → ∀ e, 0<e → ∃ d, 0<d ∧ ∀ Y, A Y → Near n d X Y →
    -e≤f X-f Y ∧ f X-f Y≤e

def ContinuousOn (n : Nat) (A : (Nat → R) → Prop) (F : (Nat → R) → Nat → R) :=
  ∀ X, A X → ∀ e, 0<e → ∃ d, 0<d ∧ ∀ Y, A Y → Near n d X Y → Near n e (F X) (F Y)

theorem Near.symm (h : Near n d X Y) : Near n d Y X := by
  intro i hi; have := h i hi; grind

theorem Near.refl (p : 0≤d) : Near n d X X := by intro i hi; grind

theorem Near.mono (h : Near n d X Y) (u : d≤e) : Near n e X Y := by
  intro i hi; have := h i hi; grind

theorem Near.tri (h : Near n d X Y) (l : Near n e Y Z) : Near n (d+e) X Z := by
  intro i hi; have := h i hi; have := l i hi; grind

theorem ContinuousOn.coord (h : ContinuousOn n A F) (i : Nat) (hi : i<n) :
    Scalar n A (fun X => F X i) := by
  intro X a e p; obtain ⟨d,u,v⟩ := h X a e p
  exact ⟨d,u,fun Y b k => v Y b k i hi⟩

theorem ContinuousOn.of_coord (h : ∀ i, i<n → Scalar n A (fun X => F X i)) :
    ContinuousOn n A F := by
  intro X a e p
  suffices w : ∀ m, m≤n → ∃ d, 0<d ∧ ∀ Y, A Y → Near n d X Y → Near m e (F X) (F Y) from
    w n (by omega)
  intro m l
  induction m with
  | zero => exact ⟨e,p,by intro Y b t i j; omega⟩
  | succ m ih =>
    obtain ⟨d,u,v⟩ := ih (by omega)
    obtain ⟨c,t,w⟩ := h m l X a e p
    obtain ⟨r,rp,s,j⟩ := smaller u t
    refine ⟨r,rp,?_⟩
    intro Y b k i q
    by_cases h : i=m
    · subst i; exact w Y b (k.mono (le_of_lt j))
    exact v Y b (k.mono (le_of_lt s)) i (by omega)

theorem ContinuousOn.comp (g : ContinuousOn n B G) (f : ContinuousOn n A F)
    (h : ∀ X, A X → B (F X)) : ContinuousOn n A (fun X => G (F X)) := by
  intro X a e p
  obtain ⟨d,u,v⟩ := g _ (h X a) e p
  obtain ⟨r,s,t⟩ := f X a d u
  exact ⟨r,s,fun Y b k => v _ (h Y b) (t Y b k)⟩

namespace Scalar

theorem comp (g : Scalar n B f) (l : ContinuousOn n A F)
    (h : ∀ X, A X → B (F X)) : Scalar n A (fun X => f (F X)) := by
  intro X a e p
  obtain ⟨d,u,v⟩ := g _ (h X a) e p
  obtain ⟨r,s,t⟩ := l X a d u
  exact ⟨r,s,fun Y b k => v _ (h Y b) (t Y b k)⟩

theorem const (a : R) : Scalar n A (fun _ => a) := by
  intro X l e p; exact ⟨e,p,by intros; grind⟩

theorem coord (i : Nat) (h : i<n) : Scalar n A (fun X => X i) :=
  fun _ _ e p => ⟨e,p,fun _ _ k => k i h⟩

theorem restrict (h : Scalar n A f) (l : ∀ X, B X → A X) : Scalar n B f := by
  intro X a e p; obtain ⟨d,u,v⟩ := h _ (l X a) e p
  exact ⟨d,u,fun Y b k => v Y (l Y b) k⟩

theorem neg (h : Scalar n A f) : Scalar n A (fun X => -f X) := by
  intro X a e p; obtain ⟨d,u,v⟩ := h X a e p
  refine ⟨d,u,?_⟩; intro Y b k; have := v Y b k; grind

theorem pair (h : Scalar n A f) (l : Scalar n A g) (a : A X) (p : 0<e) :
    ∃ d, 0<d ∧ ∀ Y, A Y → Near n d X Y →
      (-e≤f X-f Y ∧ f X-f Y≤e) ∧ (-e≤g X-g Y ∧ g X-g Y≤e) := by
  obtain ⟨d,u,v⟩ := h X a e p
  obtain ⟨c,t,w⟩ := l X a e p
  obtain ⟨r,rp,s,j⟩ := smaller u t
  exact ⟨r,rp,fun Y b k => ⟨v Y b (k.mono (le_of_lt s)), w Y b (k.mono (le_of_lt j))⟩⟩

theorem add (h : Scalar n A f) (l : Scalar n A g) : Scalar n A (fun X => f X+g X) := by
  intro X a e p
  have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  obtain ⟨d,u,v⟩ := h.pair l a (mul_pos p (inv_pos_iff.mpr (show (0:R)<2 by grind)))
  refine ⟨d,u,?_⟩; intro Y b k; have := v Y b k; grind

theorem sub (h : Scalar n A f) (l : Scalar n A g) : Scalar n A (fun X => f X-g X) := by
  simpa only [Ring.sub_eq_add_neg] using h.add l.neg

theorem max [Max R] [LawfulOrderMax R] (h : Scalar n A f) (l : Scalar n A g) :
    Scalar n A (fun X => Max.max (f X) (g X)) := by
  intro X a e p; obtain ⟨d,u,v⟩ := h.pair l a p
  refine ⟨d,u,?_⟩; intro Y b k; have := v Y b k
  classical
  simp only [max_eq_if]; grind

theorem min [Min R] [LawfulOrderMin R] (h : Scalar n A f) (l : Scalar n A g) :
    Scalar n A (fun X => Min.min (f X) (g X)) := by
  intro X a e p; obtain ⟨d,u,v⟩ := h.pair l a p
  refine ⟨d,u,?_⟩; intro Y b k; have := v Y b k
  classical
  simp only [min_eq_if]; grind
theorem mulBound (_pa : 0≤a) (pb : 0≤b) (l : -a≤x) (u : x≤a)
    (j : -b≤y) (k : y≤b) : -(a*b)≤x*y ∧ x*y≤a*b := by
  by_cases t : 0≤x
  · have := mul_le_mul_of_nonneg_left j t
    have := mul_le_mul_of_nonneg_left k t
    have := mul_le_mul_of_nonneg_right u pb
    grind
  have := mul_le_mul_of_nonpos_left j (show x≤0 by grind)
  have := mul_le_mul_of_nonpos_left k (show x≤0 by grind)
  have := mul_le_mul_of_nonneg_right l pb
  grind

theorem absBound (x : R) : ∃ b, 0<b ∧ -b≤x ∧ x≤b := by
  by_cases t : 0≤x
  · exact ⟨x+1,by grind⟩
  exact ⟨1-x,by grind⟩

theorem mul (h : Scalar n A f) (l : Scalar n A g) :
    Scalar n A (fun X => f X*g X) := by
  intro X a e p
  obtain ⟨u,up,u1,u2⟩ := absBound (f X)
  obtain ⟨v,vp,v1,v2⟩ := absBound (g X)
  have z : 0<u+v+1 := by grind
  obtain ⟨r,rp,t,k⟩ := smaller (mul_pos p (inv_pos_iff.mpr z)) (zero_lt_one (R:=R))
  have := (lt_mul_inv_iff_mul_lt _ _ z).mp t
  obtain ⟨d,s,b⟩ := h.pair l a rp
  refine ⟨d,s,?_⟩; intro Y y j
  obtain ⟨⟨m,o⟩,w⟩ := b Y y j
  have := mulBound (le_of_lt rp) (le_of_lt vp) m o v1 v2
  have := mulBound (le_of_lt rp) (show 0≤u+1 by grind) w.1 w.2
    (show -(u+1)≤f Y by grind) (show f Y≤u+1 by grind)
  grind

theorem pow (h : Scalar n A f) (j : Nat) : Scalar n A (fun X => f X^j) := by
  induction j with
  | zero => simpa only [Semiring.pow_zero] using (const (n:=n) (A:=A) (1:R))
  | succ j ih => simpa only [Semiring.pow_succ] using ih.mul h

theorem inv (h : Scalar n A f) (nz : ∀ X, A X → f X≠0) :
    Scalar n A (fun X => (f X)⁻¹) := by
  intro X a e p
  have x := nz X a
  obtain ⟨u,up,u1,u2⟩ := absBound (f X)
  have z : 0<f X*f X := by
    by_cases t : 0<f X
    · exact mul_pos t t
    have := mul_pos (show 0< -f X by grind) (show 0< -f X by grind)
    grind
  let b := (f X*f X)*(2:R)⁻¹
  have k : 0<b := mul_pos z (inv_pos_iff.mpr (by grind))
  have j : 2*b=f X*f X := by
    have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
    unfold b; grind
  obtain ⟨r,rp,t,o⟩ := smaller (mul_pos k (inv_pos_iff.mpr up)) (mul_pos p k)
  have := (lt_mul_inv_iff_mul_lt _ _ up).mp t
  obtain ⟨d,s,l⟩ := h X a r rp
  refine ⟨d,s,?_⟩; intro Y y m
  obtain ⟨v,w⟩ := l Y y m
  have := mulBound (le_of_lt rp) (le_of_lt up) v w u1 u2
  have q : b<f X*f Y := by grind
  have := mul_lt_mul_of_pos_left q p
  have := Field.mul_inv_cancel x
  have := Field.mul_inv_cancel (nz Y y)
  have yi : ((f X)⁻¹-(f Y)⁻¹)*(f X*f Y) = f Y - f X := by grind
  constructor <;> apply (mul_le_mul_iff_of_pos_right (lt_trans k q)).mp <;> rw [yi] <;> grind

theorem div (h : Scalar n A f) (l : Scalar n A g) (nz : ∀ X, A X → g X≠0) :
    Scalar n A (fun X => f X/g X) := by
  simpa only [Field.div_eq_mul_inv] using h.mul (l.inv nz)

end Scalar
end Brouwer

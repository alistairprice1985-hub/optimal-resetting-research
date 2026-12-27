import BrouwerCoefficient
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}

variable {V W : (Nat → R) → R}

theorem stretch_sup (n : Nat) (c : R) (X : Nat → R) : Supported n (stretch n c X) := by
  intro i h; simp [stretch,show ¬i<n by omega]

theorem stretch_cont (n : Nat) (c : R) : ContinuousOn n A (stretch n c) := by
  apply ContinuousOn.of_coord
  intro i l; simp only [stretch,if_pos l]
  exact (Scalar.const _).mul (((Scalar.const _).mul (Scalar.coord _ l)).sub (Scalar.const _))

def Skin (n : Nat) (Y : Nat → R) := Box n Y ∧ ∃ i, i<n ∧ (Y i=0 ∨ Y i=1)

def Definite (n : Nat) (V : (Nat → R) → R) :=
  ∀ X, Supported n X → (∃ i, i<n ∧ X i≠0) → 0<V X

theorem positiveSkin (hc : CompleteUnit R) (vb : Scalar n (Supported n) V)
    (pd : Definite n V) :
    ∃ c, 0<c ∧ ∀ Y, Skin n Y → c≤V (stretch n 1 Y) := by
  apply Classical.byContradiction
  intro fail
  let Q := fun e Y => Skin n Y ∧ V (stretch n 1 Y)<e
  have all (e : R) (l : 0<e) : ∃ Y, Q e Y := by
    apply Classical.byContradiction; intro bad
    apply fail; refine ⟨e,l,?_⟩; intro Y h
    by_cases j : V (stretch n 1 Y)<e
    · exact False.elim (bad ⟨Y,h,j⟩)
    grind
  obtain ⟨X,x,u⟩ := cluster hc Q (fun _ _ h => h.1.1)
    (fun _ _ _ _ b h => ⟨h.1,lt_of_lt_of_le h.2 b⟩) all
  have t := Field.mul_inv_cancel (show (4:R)≠0 by grind)
  obtain ⟨Y,⟨⟨_,i,j,h⟩,_⟩,v⟩ := u _ (inv_pos_iff.mpr (show (0:R)<4 by grind))
  let Z := stretch n (1:R)
  have q : Z X i≠0 := by
    have := v i j
    simp only [Z,stretch,if_pos j]; grind
  have a := pd (Z X) (stretch_sup _ _ _) ⟨i,j,q⟩
  have w := vb.comp (stretch_cont (A:=Box n) n 1) (fun _ _ => stretch_sup _ _ _)
  have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  let e := V (Z X)*(2:R)⁻¹
  have ep : 0<e := mul_pos a (inv_pos_iff.mpr (by grind))
  obtain ⟨d,l,b⟩ := w X x e ep
  obtain ⟨r,rp,s,o⟩ := smaller l ep
  obtain ⟨U,⟨y,g⟩,k⟩ := u r rp
  have tt := b U y.1 (k.mono (le_of_lt s))
  change -e≤V (Z X)-V (Z U) ∧ V (Z X)-V (Z U)≤e at tt
  change V (Z U)<r at g
  have eq : 2*e=V (Z X) := by unfold e; grind
  grind

theorem maximum_size (X : Nat → R) (p : 0<n) :
    ∃ i, i<n ∧ ∀ j, j<n → size (X j)≤size (X i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases l : 0<n
    · obtain ⟨i,k,h⟩ := ih l
      by_cases r : size (X n)≤size (X i)
      · refine ⟨i,by omega,?_⟩
        intro j u; by_cases v : j=n
        · subst j; exact r
        exact h j (by omega)
      refine ⟨n,by omega,?_⟩
      intro j u; by_cases v : j=n
      · subst j; exact le_refl _
      have := h j (by omega); grind
    exact ⟨n,by omega,by intro i s; rw [show i=n by omega]; exact le_refl _⟩

theorem scale_skin (h : Supported n X) (l : i<n) (p : 0<size (X i))
    (u : ∀ j, j<n → size (X j)≤size (X i)) :
    ∃ Y, Skin n Y ∧ stretch n 1 Y=(fun j => (size (X i))⁻¹*X j) := by
  let t := (size (X i))⁻¹
  have tp : 0<t := inv_pos_iff.mpr p
  have q : t*size (X i)=1 := Field.inv_mul_cancel (show size (X i)≠0 by grind)
  let Y := fun j => if j<n then (1+t*X j)*(2:R)⁻¹ else 0
  have e (j : Nat) (r : j<n) : 2*Y j=1+t*X j := by
    have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
    simp only [Y,if_pos r]; grind
  refine ⟨Y,⟨⟨by intro j r; simp [Y,show ¬j<n by omega],?_⟩,i,l,?_⟩,?_⟩
  · intro j r
    have := mul_le_mul_of_nonneg_left (u j r) (le_of_lt tp)
    have := mul_le_mul_of_nonneg_left (size_bounds (X j)).2.1 (le_of_lt tp)
    have := mul_le_mul_of_nonneg_left (size_bounds (X j)).2.2 (le_of_lt tp)
    have := e j r; grind
  · have := e i l; unfold size top at q; grind
  funext j
  by_cases r : j<n
  · have := e j r; change stretch n 1 Y j=t*X j
    simp only [stretch,if_pos r]; grind
  rw [stretch_sup _ _ _ _ (show n≤j by omega),h j (by omega),Semiring.mul_zero]

theorem bounded_of_positive (hc : CompleteUnit R) (p : 0<b)
    (vb : Scalar n (Supported n) V) (scale : Radial n V) (pd : Definite n V) :
    Bounded n (Ball n V b) := by
  obtain ⟨c,cp,k⟩ := positiveSkin hc vb pd
  have z := mul_pos p (inv_pos_iff.mpr cp)
  refine ⟨1+b*c⁻¹,by grind,?_⟩
  intro X h j l
  obtain ⟨i,t,u⟩ := maximum_size X (show 0<n by omega)
  have w : size (X i)≤1+b*c⁻¹ := by
    by_cases d : size (X i)≤1
    · grind
    have g : 0<size (X i) := by grind
    obtain ⟨Y,y,r⟩ := scale_skin h.1 t g u
    have q := k Y y
    rw [r] at q
    have a := inv_pos_iff.mpr g
    have v := Field.inv_mul_cancel (show size (X i)≠0 by grind)
    have m : (size (X i))⁻¹≤1 := by
      apply (mul_le_mul_iff_of_pos_right g).mp; grind
    have i1 := le_trans q (scale X h.1 _ (le_of_lt a) m)
    have i2 := mul_le_mul_of_nonneg_left h.2 (le_of_lt a)
    have i3 := mul_le_mul_of_nonneg_right (le_trans i1 i2) (le_of_lt g)
    have eq : (size (X i))⁻¹*b*size (X i)=b := by grind
    rw [eq] at i3
    have i4 := mul_le_mul_of_nonneg_right i3 (le_of_lt (inv_pos_iff.mpr cp))
    have := Field.mul_inv_cancel (show c≠0 by grind)
    have e : c*size (X i)*c⁻¹=size (X i) := by grind
    rw [e] at i4
    grind
  have := u j l; have := size_bounds (X j); grind

theorem positiveBall (hc : CompleteUnit R) (p : 0<b)
    (vb : Scalar n (Supported n) V) (scale : Radial n V) (pd : Definite n V)
    (cont : ContinuousOn n (Ball n V b) F) (maps : ∀ X, Ball n V b X → Ball n V b (F X)) :
    ∃ X, Ball n V b X ∧ F X=X :=
  ball hc p vb scale (bounded_of_positive hc p vb scale pd) cont maps

theorem Radial.quadratic (nn : ∀ X, Supported n X → 0≤V X)
    (hom : ∀ X, Supported n X → ∀ t, V (fun i => t*X i)=t*t*V X) : Radial n V := by
  intro X h t a b
  rw [hom X h]
  have := mul_le_mul_of_nonneg_right b a
  have := mul_le_mul_of_nonneg_right this (nn X h); grind

theorem Radial.max (h : Radial n V) (l : Radial n W) :
    Radial n (fun X => top (V X) (W X)) := by
  intro X s t a b
  have r := h X s t a b
  have q := l X s t a b
  have y := mul_le_mul_of_nonneg_left (show V X≤top (V X) (W X) by unfold top; grind) a
  have z := mul_le_mul_of_nonneg_left (show W X≤top (V X) (W X) by unfold top; grind) a
  simp only [top] at y z ⊢; grind

#print axioms positiveBall
end Brouwer

import BrouwerSimplex
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 180000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}


noncomputable def top (a b : R) : R := by
  classical
  exact if a≤b then b else a

theorem Scalar.topC (h : Scalar n A f) (l : Scalar n A g) :
    Scalar n A (fun X => top (f X) (g X)) := by
  intro X a e p; obtain ⟨d,u,v⟩ := h.pair l a p
  refine ⟨d,u,?_⟩; intro Y b k; have := v Y b k
  simp only [top]; grind

noncomputable def clip (a : R) := top 0 (-top (-1) (-a))

theorem clip_box (a : R) : 0≤clip a ∧ clip a≤1 := by
  unfold clip top; grind

theorem clip_eq (l : 0≤a) (u : a≤1) : clip a=a := by
  unfold clip top; grind

theorem Scalar.clipC (h : Scalar n A f) : Scalar n A (fun X => clip (f X)) :=
  (Scalar.const _).topC (((Scalar.const _).topC h.neg).neg)

theorem Supported.ext (p : Supported n X) (q : Supported n Y) (h : ∀ i, i<n → X i=Y i) :
    X=Y := by
  funext i
  by_cases k : i<n
  · exact h i k
  rw [p i (by omega),q i (by omega)]

theorem castnn (n : Nat) : 0≤(n:R) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ n ih => rw [Semiring.natCast_succ]; grind

theorem mass_bound (h : ∀ i, i<n → a * X i ≤ 1) : a * mass n X ≤ (n:R) := by
  induction n with
  | zero => rw [Semiring.natCast_zero,mass]; grind
  | succ n ih =>
    rw [mass,Semiring.natCast_succ]
    have := ih (fun i l => h i (by omega))
    have := h n (by omega); grind

/-- Brouwer fixed point theorem on the unit cube, arbitrary dimension. -/
theorem cube (hc : CompleteUnit R) (cont : ContinuousOn n (Box n) F)
    (maps : ∀ X, Box n X → Box n (F X)) : ∃ X, Box n X ∧ F X=X := by
  let a := (n:R)+1
  let C := fun X : Nat → R => fun i => clip (a * X i)
  have cb (X) (b : Box n X) : Box n (C X) := by
    refine ⟨?_,fun _ _ => clip_box _⟩
    intro i l; unfold C; rw [b.1 i l,Semiring.mul_zero,clip_eq (le_refl _) zero_le_one]
  have cc : ContinuousOn n (Box n) C :=
    ContinuousOn.of_coord (fun i l => ((Scalar.const _).mul (Scalar.coord _ l)).clipC)
  let G := fun X : Nat → R => fun i => a*X i-F (C X) i
  have cg : ContinuousOn n (Box n) G := ContinuousOn.of_coord
    (fun i l => ((Scalar.const a).mul (Scalar.coord _ l)).sub ((cont.comp cc cb).coord i l))
  have m : ∀ X, Box n X → (∀ i, i<n → G X i≤0) → mass n X≠1 := by
    intro X b h e
    have y := maps _ (cb _ b)
    have s : a * mass n X≤(n:R) := mass_bound (by
      intro i l; have T := (y.2 i l).2
      have j := h i l; unfold G at j; grind (ematch := 0))
    rw [e] at s
    unfold a at s; grind (ematch := 0)
  have o : ∀ X, Box n X → ∀ i, i<n → X i=0 → G X i≤0 := by
    intro X b i j e
    have T := ((maps _ (cb _ b)).2 i j).1; unfold G; rw [e,Semiring.mul_zero]; grind (ematch := 0)
  obtain ⟨X,b,t⟩ := simplex hc cg m o
  have y := maps _ (cb _ b)
  refine ⟨C X,cb X b,y.1.ext (cb X b).1 ?_⟩
  intro i l
  have e : a*X i=F (C X) i := by have j := t i l; unfold G at j; grind (ematch := 0)
  change F (C X) i=clip (a * X i)
  rw [e,clip_eq (y.2 _ l).1 (y.2 _ l).2]

theorem miranda (hc : CompleteUnit R) (cont : ContinuousOn n (Box n) F)
    (lo : ∀ X, Box n X → ∀ i, i<n → X i=0 → F X i≤0)
    (hi : ∀ X, Box n X → ∀ i, i<n → X i=1 → 0≤F X i) :
    ∃ X, Box n X ∧ ∀ i, i<n → F X i=0 := by
  let C := fun X : Nat → R => fun i => if i<n then clip (X i-F X i) else 0
  have cc : ContinuousOn n (Box n) C := by
    apply ContinuousOn.of_coord
    intro i l; simp only [C,if_pos l]
    exact ((Scalar.coord i l).sub (cont.coord i l)).clipC
  have cb : ∀ X, Box n X → Box n (C X) := by
    intro X _
    exact ⟨by intro i j; simp [C,show ¬i<n by omega],
      by intro i j; simp only [C,j,if_true]; exact clip_box _⟩
  obtain ⟨X,b,h⟩ := cube hc cc cb
  refine ⟨X,b,?_⟩; intro i j
  have := congrFun h i
  simp only [C,j,if_true,clip,top] at this
  have T := lo X b i j; have U := hi X b i j; grind (ematch := 0)

#print axioms cube
#print axioms miranda
end Brouwer

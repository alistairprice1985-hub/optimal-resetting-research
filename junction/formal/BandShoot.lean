import BandSpace
import VolBounded
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}
variable {K M r : R}

/-- Bounded positive polynomial supersolution for the terminal equation. -/
theorem bandPowerGap (p : Inside 1 x) (q : Inside 1 y) (n : Nat) :
    ((n:R)+1)*(y-low x y)*(2-y)^n ≤ 2*(2-x)^n := by
  have px := p.1
  have py := p.2
  have sx := q.1
  have sy := q.2
  have a := High.pow_nn (show 0 ≤ 2-x by grind) n
  unfold low
  split
  · next h =>
    have b (i : Nat) : (2-y)^(i+1)+((i:R)+1)*(y-x)*(2-y)^i ≤ (2-x)^(i+1) := by
      induction i with
      | zero => simp only [Semiring.pow_succ,Semiring.natCast_zero,Semiring.pow_zero]; grind
      | succ i ih =>
        have hi := Moments.cast_nn (R:=R) i
        have t := mul_le_mul_of_nonneg_right ih (show 0 ≤ 2-x by grind)
        have u := mul_nonneg (show 0 ≤ (i:R)+1 by grind)
          (mul_nonneg (sq_nonneg (a:=y-x)) (High.pow_nn (show 0 ≤ 2-y by grind) i))
        simp only [Semiring.natCast_succ,Semiring.pow_succ] at t ⊢
        grind
    have k := b n
    have u := High.pow_nn (show 0 ≤ 2-y by grind) (n+1)
    have j := mul_nonneg px a
    rw [Semiring.pow_succ,Semiring.pow_succ] at k
    rw [Semiring.pow_succ] at u
    grind
  grind

def Down (X f : T → R) := ∀ t s, X t ≤ X s → f s ≤ f t
def Range (X W f : T → R) := Down X f ∧ ∀ t, 0 ≤ f t ∧ f t ≤ W t

theorem antiFixed (hc : CompleteUnit R) {W : T → R} {F : (T → R) → T → R}
    (z : ∀ t, 0 ≤ W t) (good : ∀ f, Range X W f → Range X W (F f))
    (mono : ∀ f g, Range X W f → Range X W g → (∀ t, f t ≤ g t) → ∀ t, F f t ≤ F g t) :
    ∃ U, Range X W U ∧ ∀ t, U t=F U t := by
  let S := fun f => Range X W f ∧ ∀ t, f t ≤ F f t
  have bot : S (fun _ => 0) := by
    have k : Range X W (fun _ => 0) := ⟨fun _ _ _ => le_refl _,fun t => ⟨le_refl _,z t⟩⟩
    exact ⟨k,fun t => ((good _ k).2 t).1⟩
  have lub (t : T) := High.boundedLub hc (fun x => ∃ f, S f ∧ x=f t)
    ⟨_,bot,rfl⟩ (show 0 < 1+W t by have := z t; grind) (by
      rintro _ ⟨f,q,rfl⟩
      exact ⟨(q.1.2 t).1,le_trans (q.1.2 t).2 (by grind)⟩)
  let U := fun t => Classical.choose (lub t)
  have high (f) (q : S f) (t : T) : f t ≤ U t :=
    (Classical.choose_spec (lub t)).1 _ ⟨f,q,rfl⟩
  have least (t : T) (x : R) (q : ∀ f, S f → f t ≤ x) : U t ≤ x := by
    apply (Classical.choose_spec (lub t)).2
    rintro _ ⟨f,h,rfl⟩
    exact q f h
  have ok : Range X W U :=
    ⟨fun t s h => least s _ (fun f q => le_trans (q.1.1 t s h) (high f q t)),
     fun t => ⟨high _ bot t,least t _ (fun _ q => (q.1.2 t).2)⟩⟩
  have post (t : T) := least t (F U t) (fun f q =>
    le_trans (q.2 t) (mono f U q.1 ok (high f q) t))
  have fu := good U ok
  have top := high (F U) ⟨fu,mono U _ ok fu post⟩
  exact ⟨_,ok,fun t => le_antisymm (post t) (top t)⟩

#print axioms antiFixed
#print axioms bandPowerGap
end Band

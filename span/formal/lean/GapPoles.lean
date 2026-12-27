import GapFurther
import GapCross

/-! Real-rootedness of the one-step extension. Two outer points turn the
pole signs into a single finite interlacing test. -/
noncomputable section
open Polynomial
namespace BrownianSpan

private theorem extendAway {s : Finset ℝ} {z : ℝ} (hz : z ∉ s) (c : ℝ) (d : ℝ → ℝ) :
    eval z (extend s c d) = (z-c-∑ x ∈ s, d x/(z-x)) * eval z (base s) := by
  rw [extend,eval_sub,eval_mul,eval_sub,eval_X,eval_C,eval_finset_sum,
    sub_mul (z-c),Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have ne : z-x ≠ 0 := sub_ne_zero.mpr (by intro e; exact hz (e.symm ▸ hx))
  rw [eval_C_mul,baseAt hx,eval_mul,eval_sub,eval_X,eval_C]
  field_simp

private theorem poleSum {s : Finset ℝ} {z : ℝ} {d : ℝ → ℝ}
    (h : ∀ x ∈ s, 0 < d x) (hz : ∀ x ∈ s, 1 ≤ |z-x|) :
    |∑ x ∈ s, d x/(z-x)| ≤ ∑ x ∈ s, d x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x hx
  rw [abs_div,abs_of_pos (h x hx),div_le_iff₀ (by linarith [hz x hx] : 0 < |z-x|)]
  exact le_mul_of_one_le_right (h x hx).le (hz x hx)

private theorem selectorInsert {s : Finset ℝ} {y x : ℝ} (hy : y ∉ s) (h : x ≠ y) :
    selector (insert y s) x = (X-C y)*selector s x := by
  rw [selector, Finset.erase_insert_of_ne h.symm, Finset.prod_insert]
  · rfl
  exact fun hx => hy (Finset.mem_of_mem_erase hx)

private theorem selectorSelf {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) :
    selector (insert x s) x = base s := by
  rw [selector,Finset.erase_insert hx]
  rfl

theorem extendRoots (s : Finset ℝ) (c : ℝ) (d : ℝ → ℝ) (h : ∀ x ∈ s, 0 < d x) :
    ∃ r : Finset ℝ, r.card = s.card+1 ∧ ∀ x ∈ r, eval x (extend s c d) = 0 := by
  classical
  let B := ∑ x ∈ s, d x
  let A := ∑ x ∈ s, |x|
  let z := 1+|c|+A+B
  have bp : 0 ≤ B := Finset.sum_nonneg (fun x hx => (h x hx).le)
  have ap : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have zp : 0 < z := by dsimp [z]; positivity
  have range (x : ℝ) (hx : x ∈ s) : -z+1 ≤ x ∧ x ≤ z-1 := by
    have ha : |x| ≤ A := Finset.single_le_sum (f:=fun y : ℝ => |y|)
      (fun y _ => abs_nonneg y) hx
    dsimp [z]
    constructor <;> linarith [le_abs_self x, neg_le_abs x,abs_nonneg c]
  have lo : -z ∉ s := by intro h'; linarith [(range _ h').1]
  have hi : z ∉ s := by intro h'; linarith [(range _ h').2]
  have sep : -z ≠ z := by linarith
  have lo' : -z ∉ insert z s := by simpa only [Finset.mem_insert,not_or] using And.intro sep lo
  have low : -z-c-(∑ x ∈ s, d x/(-z-x)) < 0 := by
    have f := poleSum (z:= -z) h (fun x hx => by linarith [(range x hx).1,neg_le_abs (-z-x)])
    have f' := (abs_le.mp f).1
    change -B ≤ _ at f'
    have cz : |c|+B < z := by dsimp [z]; linarith
    linarith [neg_le_abs c]
  have high : 0 < z-c-(∑ x ∈ s, d x/(z-x)) := by
    have f := poleSum (z:= z) h (fun x hx => by linarith [(range x hx).2,le_abs_self (z-x)])
    have f' := (abs_le.mp f).2
    change _ ≤ B at f'
    have cz : |c|+B < z := by dsimp [z]; linarith
    linarith [le_abs_self c]
  let t := insert (-z) (insert z s)
  have test : ∀ x ∈ t, 0 < eval x (extend s c d)*eval x (selector t x) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · have top : base (insert z s) = (X-C z)*base s := by
        rw [baseAt (Finset.mem_insert_self z s),selectorSelf hi]
      rw [selectorSelf lo',top,eval_mul,eval_sub,eval_X,eval_C,extendAway lo]
      have aux := mul_pos_of_neg_of_neg low (show -z-z < 0 by linarith)
      linarith only [mul_pos aux (sq_pos_of_ne_zero (baseOff lo))]
    rcases Finset.mem_insert.mp h' with rfl | h''
    · rw [selectorInsert lo' sep.symm,selectorSelf hi,eval_mul,eval_sub,eval_X,eval_C,
        extendAway hi]
      have aux := mul_pos high (show 0 < z - -z by linarith)
      linarith only [mul_pos aux (sq_pos_of_ne_zero (baseOff hi))]
    obtain ⟨r₁,r₂⟩ := range x h''
    have nx : x ≠ -z := by linarith
    have nz : x ≠ z := by linarith
    rw [selectorInsert lo' nx, selectorInsert hi nz, eval_mul,eval_sub,eval_X,
      eval_C,eval_mul,eval_sub,eval_X,eval_C,extendAt h'']
    have aa := mul_pos (h x h'') (show 0 < x - -z by linarith)
    have bb := mul_pos aa (show 0 < z - x by linarith)
    linarith only [mul_pos bb (sq_pos_of_ne_zero (selectorNe s x))]
  obtain ⟨r,hr,hv⟩ := interlace (show t.Nonempty from ⟨-z,Finset.mem_insert_self _ _⟩) test
  refine ⟨r,?_,hv⟩
  dsimp only [t] at hr
  rw [Finset.card_insert_of_notMem lo',Finset.card_insert_of_notMem hi] at hr
  omega

#print axioms extendRoots
end BrownianSpan

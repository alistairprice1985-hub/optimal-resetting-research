import TaylorBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a : Nat → R} {r h m : R}

variable {u v : Nat → R} {x y t : R} {A B : R → R}
theorem combine (hc : CompleteUnit R)
    (p : ∀ i, 0 ≤ u i) (q : ∀ i, 0 ≤ v i)
    (b : High.Sum u x) (c : High.Sum v y) (ht : 0 ≤ t) :
    High.Sum (fun i => u i+t*v i) (x+t*y) := by
  let w := fun i => u i+t*v i
  have nn : ∀ i, 0 ≤ w i := by
    intro i; have := p i; have := mul_nonneg ht (q i); unfold w; grind
  have split (n : Nat) : Moments.partialSum w n =
      Moments.partialSum u n+t*Moments.partialSum v n := by
    induction n with
    | zero => simp only [Moments.partialSum]; grind
    | succ n ih =>
      rw [Moments.partialSum,ih,Moments.partialSum,Moments.partialSum]
      unfold w; grind
  have ub (n : Nat) : Moments.partialSum w n ≤ x+t*y := by
    rw [split]
    have := b.1 n; have := mul_le_mul_of_nonneg_left (c.1 n) ht
    grind
  have d : Mix.Data w (fun _ => 0) 0 (x+t*y) := ⟨nn,by intros; grind,ub⟩
  obtain ⟨z,l⟩ := Mix.boundedSum hc d zero_le_one nn (by intro i; grind)
  have := High.transferSum (a:=-1) (b:=-t) (c:=1) p q nn b c l
    (by intro i; unfold w; grind)
  refine ⟨ub,fun x h => ?_⟩
  have := l.2 x h
  grind

def Represents (a : Nat → R) (A : R → R) := ∀ r, 0 ≤ r → High.Sum (term a r) (A r)

theorem error (hc : CompleteUnit R) (p : Entire a)
    (f : Represents a A) (g : Represents (delta a) B)
    (hr : 0 ≤ r) (hh : 0 ≤ r+h) (hu : h ≤ 1) :
    0 ≤ A (r+h)-A r-h*B r ∧ A (r+h)-A r-h*B r ≤ h^2*A (r+1+1) := by
  have nn (i : Nat) : 0 ≤ dterm a r i := mul_nonneg (p.nn i) (md_bound hr i).1
  have b := unshift (g r hr)
  have s := f (r+h) hh
  have j : 0 ≤ r+1+1 := by grind
  have k := combine hc (p.pos hr) (p.pos j) (f r hr) (f _ j) (sq_nonneg (a:=h))
  have t := High.transferSum (a:=1) (b:=-1) (c:=-h) (p.pos hh) (p.pos hr) nn s (f r hr) b
    (by
      intro i
      have l := mul_nonneg (p.nn i) (md_err hr hh hu i).1
      unfold term dterm; grind)
  have u (i : Nat) : 0 ≤ term a r i+h^2*term a (r+1+1) i := by
    have := p.pos hr i; have := mul_nonneg (sq_nonneg (a:=h)) (p.pos j i)
    grind
  have e := High.transferSum (a:=-1) (b:=1) (c:=h) (p.pos hh) u nn s k b
    (by
      intro i
      have l := mul_le_mul_of_nonneg_left (md_err hr hh hu i).2 (p.nn i)
      unfold term dterm; grind)
  grind

theorem derive (hc : CompleteUnit R) (p : Entire a)
    (f : Represents a A) (g : Represents (delta a) B) : D A B := by
  classical
  apply D.ofJet
  intro r hr
  let C := A (r+1+1)
  have hn : 0 ≤ C := (f _ (show 0 ≤ r+1+1 by grind)).1 0
  have k (h : R) (l : 0 ≤ r+h) (u : h ≤ 1) :
      -h^2*C ≤ A (r+h)-A r-h*B r ∧ A (r+h)-A r-h*B r ≤ h^2*C := by
    have t := error hc p f g hr l u
    have := mul_nonneg (sq_nonneg (a:=h)) hn
    unfold C at *
    grind
  let e := fun h => A (r+h)-A r-h*B r
  let w : Fn R := fun _ h => if 0 ≤ r+h then (h^2)⁻¹*e h else 0
  have eq (h : R) (h0 : h ≠ 0) : h^2*((h^2)⁻¹*e h) = e h := by
    have a := Field.inv_mul_cancel (a:=h) h0
    have t : h^2 ≠ 0 := by
      have l := congrArg (fun x => x^2) a
      dsimp only at l
      intro z
      have v : h^2*(h⁻¹)^2 = 1 := by grind
      rw [z] at v; grind
    have := Field.inv_mul_cancel (a:=h^2) t
    rw [←Semiring.mul_assoc]
    grind
  refine ⟨1,zero_lt_one,w,?_,?_⟩
  · refine ⟨1+C,by grind,?_⟩
    intro a h _ _ _ hu
    unfold w
    split
    · next l =>
      by_cases t : h=0
      · subst h; unfold e; grind
      have hs : 0 < h^2 := by
        by_cases u : 0 < h
        · have := mul_pos u u; grind
        have d : h < 0 := by grind
        have := mul_pos_of_neg_of_neg d d; grind
      have b := eq h t
      have := k h l hu
      constructor <;> apply YLow.cancel hs <;> unfold e at * <;> grind
    · grind
  intro h _ _ hx
  unfold w
  rw [if_pos hx]
  by_cases t : h=0
  · subst h; grind
  have := eq h t
  unfold e at *
  grind

#print axioms derive
end Short.Taylor

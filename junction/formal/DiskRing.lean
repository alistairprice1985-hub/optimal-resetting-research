import DiskGlue
import DiskMax
import DiskDivide
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {f g F : Plane R}
theorem maxIf (hc : CompleteUnit R) (hr : 0 < r)
    (cont : ∀ a b, rad Z a b ≤ r^2 → Cont f a b)
    (jet : ∀ a b, rad Z a b < r^2 → B < f a b → LogJet f a b) (nn : 0 ≤ B)
    (edge : ∀ a b, rad Z a b = r^2 → f a b ≤ B)
    (pt : rad Z x y ≤ r^2) : f x y ≤ B := by
  by_cases h : B < f x y
  · have pr : 0 < r^2 := by have := mul_pos hr hr; grind
    obtain ⟨e,he,t,_⟩ := smaller (mul_pos (show 0 < f x y-B by grind)
      (inv_pos_iff.mpr pr)) hr
    have t1 := (lt_mul_inv_iff_mul_lt _ _ pr).mp t
    let g := fun a b => f a b + e*rad Z a b
    have v : ∀ a b, rad Z a b ≤ r^2 → Cont g a b :=
      fun a b p => (cont _ _ p).add ((Cont.const e).mul (radCont Z))
    obtain ⟨i,j,p,hi⟩ := DiskProof.extreme hc hr v
    have w := hi x y pt
    have l := mul_le_mul_of_nonneg_left p (show 0 ≤ e by grind)
    have m := mul_nonneg (show 0 ≤ e by grind) (radNN Z x y)
    unfold g at w
    have big : B < f i j := by grind
    have int : rad Z i j < r^2 := by
      by_cases q : rad Z i j = r^2
      · have := edge i j q; grind
      grind
    exact False.elim (noInterior (jet _ _ int big) (by grind) he int hi)
  grind


open Classical in
noncomputable def floorAt (A : R) (f : Plane R) : Plane R :=
  fun x y => if A < f x y then f x y else A

theorem floor_cont (h : Cont f x y) (A : R) : Cont (floorAt A f) x y := by
  intro e he
  apply (h e he).imp
  intro i j v
  unfold Close floorAt at *
  split <;> split <;> grind

theorem floorPos (p : 0 < A) : 0 < floorAt A f x y := by unfold floorAt; split <;> grind

theorem floorJet (h : LogJet f x y) (k : Cont f x y) (p : A < f x y) :
    LogJet (floorAt A f) x y :=
  h.localEq ((k.lower p).imp (fun _ _ v => by rw [floorAt,if_pos v]))

theorem Cont.pow (e : Cont f x y) (n : Nat) :
    Cont (fun i j => (f i j)^n) x y := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact Cont.const _
  | succ n ih => simp only [Semiring.pow_succ _ n]; exact ih.mul e

theorem LogJet.pow (e : LogJet f x y) (n : Nat) :
    LogJet (fun i j => (f i j)^n) x y := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact LogJet.const _
  | succ n ih => simp only [Semiring.pow_succ _ n]; exact ih.mul e

/-- Annulus comparison, with a positive floor on the denominator
    in the inner disk. -/
theorem ringBound (hc : CompleteUnit R) (hr : 0 < r)
    (reg : Regular Z r f) (top : Regular Z r g) (bot : Regular Z r F)
    (na : 0 < A) (nn : 0 ≤ B)
    (edge : ∀ i j, rad Z i j = r^2 → f i j ≤ B ∧ g i j = F i j)
    (hole : ∀ i j, rad Z i j ≤ r^2 → F i j ≤ A → f i j*(g i j*A⁻¹)^n ≤ B)
    (pt : rad Z x y ≤ r^2) (e : A < F x y) :
    f x y*(g x y*(F x y)⁻¹)^n ≤ B := by
  let u := fun i j => f i j*(g i j*(floorAt A F i j)⁻¹)^n
  have a : ∀ i j, rad Z i j ≤ r^2 → Cont u i j := by
    intro i j h
    exact (reg.cont _ _ h).mul (((top.cont _ _ h).mul
      ((floor_cont (bot.cont _ _ h) A).inv (floorPos na))).pow n)
  have h : ∀ i j, rad Z i j ≤ r^2 → B < u i j → A < F i j := by
    intro i j k l
    by_cases z : A < F i j
    · exact z
    unfold u at l
    rw [floorAt,if_neg z] at l
    have := hole _ _ k (by grind)
    grind
  have j : ∀ i j, rad Z i j < r^2 → B < u i j → LogJet u i j := by
    intro i j k l
    have v := floorJet (bot.jet _ _ k) (bot.cont i j (by grind)) (h i j (by grind) l)
    exact (reg.jet _ _ k).mul (((top.jet _ _ k).mul (v.inv (floorPos na))).pow n)
  have b : ∀ i j, rad Z i j = r^2 → u i j ≤ B := by
    intro i j k
    by_cases z : B < u i j
    · have m := h i j (by grind) z
      obtain ⟨t,v⟩ := edge i j k
      unfold u at z
      rw [floorAt,if_pos m,v,Field.mul_inv_cancel (by grind),Semiring.one_pow] at z
      grind
    grind
  have out := maxIf hc hr a j nn b pt
  unfold u at out
  rw [floorAt,if_pos e] at out
  exact out

#print axioms ringBound

end DiskProof

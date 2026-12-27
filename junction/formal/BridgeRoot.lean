import BridgeInner
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {u z' : C R}

theorem nearPos (pa : 0 < a) (s : 4*mag (u-real (a^2)) ≤ a^2) : 0 < u.re := by
  have h := magSq (u-real (a^2))
  have v := sq_nonneg (a:=(u-real (a^2)).im)
  have d : a^2-u.re ≤ mag (u-real (a^2)) := by
    apply sq_le (magNN _)
    rw [h]
    simp only [subRe,realRe]
    grind
  have := square pa
  grind

theorem rootAux (p : 0 < x) (h : 2*x^2=mag u+u.re) :
    ∃ y, C.mk x y*C.mk x y=u := by
  let y := u.im*(2*x)⁻¹
  have z : 2*x*y=u.im := by
    have v := Field.mul_inv_cancel (show 2*x≠0 by grind)
    unfold y
    grind
  have e : (2*x*y)^2=u.im^2 := by rw [z]
  have j : (2*x^2-u.re)^2=u.re^2+u.im^2 := by
    rw [show 2*x^2-u.re=mag u by grind]
    exact magSq u
  have s : x^2-y^2=u.re := by
    have v := square p
    have t : x^2*(x^2-y^2-u.re)=0 := by grind
    have w := congrArg (fun a => (x^2)⁻¹*a) t
    dsimp only at w
    rw [←Semiring.mul_assoc,Field.inv_mul_cancel (by grind)] at w
    grind
  refine ⟨y,?_⟩
  apply ext <;> simp <;> grind

theorem rootNear (hc : CompleteUnit R) (pa : 0 < a) (s : 4*mag (u-real (a^2)) ≤ a^2) :
    ∃ x y, 0 < x ∧ C.mk x y*C.mk x y=u ∧ 16*((x-a)^2+y^2) ≤ a^2 := by
  have t := nearPos pa s
  have b : 0 < (2:R) := by grind
  have p := mul_pos (show 0 < mag u+u.re by have := magNN u; grind) (inv_pos_iff.mpr b)
  obtain ⟨x,q,e⟩ := positiveRoot hc p
  have r : 2*x^2=mag u+u.re := by
    have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
    rw [e]
    grind
  obtain ⟨y,h⟩ := rootAux q r
  let z := C.mk x y
  have m : (z-real a)*(z+real a)=u-real (a^2) := by
    rw [← h]
    unfold z
    apply ext <;> simp <;> grind
  have l : a ≤ mag (z+real a) := by
    apply sq_le (magNN _)
    rw [magSq]
    unfold z
    simp only [addRe,addIm,realRe,realIm]
    have := mul_pos pa q
    have := square q
    have := sq_nonneg (a:=y)
    grind
  rw [←m,magMul] at s
  have d := mul_le_mul_of_nonneg_left l (magNN (z-real a))
  have v : 4*mag (z-real a) ≤ a := (mul_le_mul_iff_of_pos_left pa).mp (by grind)
  have w := powWeak (show 0 ≤ 4*mag (z-real a) by have := magNN (z-real a); grind) v 2
  rw [Moments.pow_mul_base,magSq] at w
  unfold z at w
  simp only [subRe,subIm,realRe,realIm] at w
  exact ⟨x,y,q,h,by grind⟩

#print axioms rootNear

end Bridge

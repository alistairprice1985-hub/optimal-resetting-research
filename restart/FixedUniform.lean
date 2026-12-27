import FixedLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
variable {xs : List R} {e t K L w : R}

theorem tiny (a : R) (b : 0 < B) : ∃ c, 0 < c ∧ c*a < B := by
  by_cases g : 0 < a
  · obtain ⟨d,p,k,_⟩ := smaller (mul_pos b (inv_pos_iff.mpr g)) b
    exact ⟨d,p,(lt_mul_inv_iff_mul_lt _ _ g).mp k⟩
  exact ⟨1,zero_lt_one,by grind⟩

theorem tiny2 (a c : R) (b : 0 < B) (d : 0 < D) :
    ∃ L, 0 < L ∧ L*a < B ∧ L*c < D := by
  obtain ⟨u,p,q⟩ := tiny a b
  obtain ⟨v,r,s⟩ := tiny c d
  obtain ⟨z,f,g,h⟩ := smaller p r
  refine ⟨z,f,?_,?_⟩
  · by_cases i : 0 ≤ a
    · have := mul_le_mul_of_nonneg_right (le_of_lt g) i; grind
    have := mul_le_mul_of_nonneg_left (show a ≤ 0 by grind) (le_of_lt f); grind
  · by_cases i : 0 ≤ c
    · have := mul_le_mul_of_nonneg_right (le_of_lt h) i; grind
    have := mul_le_mul_of_nonneg_left (show c ≤ 0 by grind) (le_of_lt f); grind

theorem budget (n : Nat) (p : 0 < w) :
    ∃ K L e : R, 0 < L ∧ L*(3^n+2*K*e) < w ∧
      ∀ t, -L ≤ t → t ≤ L → Config n K L e t := by
  let K := cost R (n+n) n
  obtain ⟨e,ep,h⟩ := tiny (4*((n+n:R)+1)*K) (zero_lt_one (R:=R))
  obtain ⟨a,ap,u,v⟩ := tiny2 (((n:R)+1)*3^n*3^n)
    (2*((n:R)+1)*(2*(3^n+2*K*e)+K*e)*K) ep (zero_lt_one (R:=R))
  obtain ⟨L,lp,s,j⟩ := tiny2 (3^n+2*K*e) (1:R) p ap
  refine ⟨K,L,e,lp,s,fun t l r => ⟨ep,rfl,?_,?_,by grind,l,r⟩⟩
  · have := mul_le_mul_of_nonneg_left (le_of_lt u) (le_of_lt lp)
    have := mul_lt_mul_of_pos_right (show L < a by grind) ep
    apply (mul_le_mul_iff_of_pos_right ap).mp; grind
  · have := mul_le_mul_of_nonneg_left (le_of_lt v) (le_of_lt lp)
    apply (mul_le_mul_iff_of_pos_right ap).mp; grind

structure Solution (xs : List R) (w e : R) where
  f : R → R
  q : R → R
  size : Bound xs.length w f
  qpoly : Expr q
  anchor : f 0 = e
  small : ∀ x, 0 ≤ x → x ≤ 1 → -1 ≤ 2*q x ∧ 2*q x ≤ 1
  eq : ∀ x, 0 ≤ x → x ≤ 1 → E 1 f x + f x*f x =
    e*(1+e)*roots xs x*(1+x*q x)

theorem scaled (h : Expr p) (t x : R) :
    E 1 (fun y => t*p y) x = t*E 1 p x := by
  obtain ⟨_,_,d⟩ := h.diff
  rw [eqE ((Diff.const t).mul d),eqE d]
  grind

theorem uniform (hc : CompleteUnit R) (n : Nat) (p : 0 < w)
    (sw : 4*((n:R)+1)*w < 1) :
    ∃ δ : R, 0 < δ ∧ 4*δ < 1 ∧ ∀ xs : List R, xs.length=n → Nodes xs →
      ∀ e, -δ ≤ e → e ≤ δ → Nonempty (Solution xs w e) := by
  obtain ⟨K,L,b,lp,j,h⟩ := budget n p
  obtain ⟨δ,dp,a,d⟩ := tiny2 2 4 lp (zero_lt_one (R:=R))
  refine ⟨δ,dp,by grind,?_⟩
  intro xs len u e l r
  subst n
  let t := e*(1+e)
  have z := Universal.interval l r (show -(2:R) ≤ 1+e by grind) (show 1+e ≤ 2 by grind)
  have hi := h t (by unfold t; grind) (by unfold t; grind)
  obtain ⟨f,q,hf,hq,eq⟩ := solve hc u hi
  have sf := mono (Universal.times hf hi.lo hi.hi) (le_of_lt j)
  have id (x : R) (xl : 0 ≤ x) (xu : x ≤ 1) :
      E 1 (fun y => t*f y) x + (t*f x)*(t*f x)=t*roots xs x*(1+x*q x) := by
    have k := eq x (by grind) xu
    unfold error at k
    rw [scaled (asExpr hf)]
    have := congrArg (t * ·) k
    grind
  refine ⟨⟨_,q,sf,asExpr hq,?_,?_,id⟩⟩
  · have g := id 0 (le_refl _) zero_le_one
    obtain ⟨_,_,j⟩ := (asExpr sf).diff
    rw [eqE j,root0] at g
    have s := atUnit sf (x:=0) (by grind) (by grind)
    have m : 1+t*f 0+e ≠ 0 := by grind
    have v := Minimal.cancel m (b:=t*f 0-e) (by unfold t at *; grind)
    grind
  · intro x xl xu
    have := atUnit hq (x:=x) (by grind) xu
    have := hi.small
    simp only [Semiring.natCast_add] at *
    grind

#print axioms uniform
end Fixed

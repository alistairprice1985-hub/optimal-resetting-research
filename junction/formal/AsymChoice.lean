import AsymProfile
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {x T Y F N G b c A M : R}

structure Choice (b c A F N Y : R) : Prop where
  Fpos : 0 < F
  Npos : 0 < N
  Ypos : 0 < Y
  Ylt : Y < 1
  Yeq : N*Y=3*F
  tight : A < 6*F
  small : 6*F < 1/6
  margin : b*(3*F)*((3*F)*(1/6))+c*(3*F)^2 < N*(c*b*(3*F)*(6*F-A))

theorem chooseF (ha : 0 < A) (cap : A < 1/6) (gap : A < 6*G) :
    ∃ F, 0 < F ∧ F ≤ G ∧ (6*G < 1/6 → F=G) ∧ A < 6*F ∧ 6*F < 1/6 := by
  by_cases h : 6*G < 1/6
  · exact ⟨G,by grind,le_refl _,fun _ => rfl,gap,h⟩
  obtain ⟨e,p,q,t⟩ := smaller (show 0 < 1/6-A by grind) (show 0 < 6*G-A by grind)
  have v := cancel (A+e) (show (0:R)<6 by grind)
  refine ⟨(A+e)/6,?_,?_,fun u => False.elim (h u),?_,?_⟩
  all_goals grind

theorem large (a : R) (p : 0 < M) (t : 0 < x) :
    ∃ N, M<N ∧ a<N*x := by
  let N := M+((a^2+1)/x)
  have h := cancel (a^2+1) t
  have := sq_nonneg (a:=a)
  have := sq_nonneg (a:=a-1)
  have := mul_pos t p
  have l : 0 < (a^2+1)/x :=
    (mul_lt_mul_iff_of_pos_left t).mp (by rw [h]; grind)
  refine ⟨N,by unfold N; grind,?_⟩
  unfold N
  rw [show (M+(a^2+1)/x)*x = x*M+x*((a^2+1)/x) by grind,h]
  grind

theorem choose (hb : 0 < b) (hc : 0 < c) (ha : 0 < A)
    (cap : A < 1/6) (gap : A < 6*G) :
    ∃ F N Y, Choice b c A F N Y ∧ F ≤ G ∧ (6*G<1/6 → F=G) := by
  obtain ⟨F,f,k,h,i,j⟩ := chooseF ha cap gap
  have m : 0 < 3*F := by grind
  have z := mul_pos (mul_pos (mul_pos hc hb) m) (show 0 < 6*F-A by grind)
  obtain ⟨N,u,v⟩ := large (b*(3*F)*((3*F)*(1/6))+c*(3*F)^2) m z
  have n := lt_trans m u
  have y := cancel (3*F) n
  exact ⟨F,N,3*F/N,⟨f,n,(mul_lt_mul_iff_of_pos_left n).mp (by rw [y]; grind),
    (mul_lt_mul_iff_of_pos_left n).mp (by rw [y]; grind),y,i,j,v⟩,k,h⟩

theorem limitMargin (q : Choice w.b w.c w.A F N Y) :
    0 < (profile F N T Y 0).bend w := by
  have v := cancel ((3*F)^2) q.Npos
  have e := q.margin
  have z := congrArg (w.c * ·) v
  dsimp only at z
  simp only [Scaled.bend,Scaled.B,Scaled.Q,Scaled.A,Scaled.V,profile,m0,p0 q.Fpos,n0,d0,
    Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero,q.Yeq]
  grind

theorem limitGood (q : Choice w.b w.c w.A F N Y) (T : R) :
    (profile F N T Y 0).Good w := by
  refine ⟨?_,?_,?_,?_,?_,limitMargin q⟩
  · simpa only [profile,p0 q.Fpos] using q.tight
  · simpa only [profile,p0 q.Fpos] using q.small
  · simpa only [profile,Semiring.mul_zero,Semiring.add_zero] using q.Ylt
  · have h := mul_pos (mul_pos w.hb (show 0 < 3*F by have := q.Fpos; grind)) w.ha
    simp only [Scaled.first,profile,m0,Semiring.zero_mul]
    grind
  have k := mul_pos w.hc (show 0 < 3*F by have := q.Fpos; grind)
  have u := congrArg (· * (3*F)) w.unit
  have l := cancel (N*N*Y) q.Npos
  have j := congrArg (N * ·) q.Yeq
  dsimp only at j u
  have e : N*N*Y/N=3*F := by
    apply le_antisymm
    all_goals apply (mul_le_mul_iff_of_pos_left q.Npos).mp
    all_goals rw [l]; grind
  simp only [Scaled.last,Scaled.Q,profile,m0,n0,d0,e,Semiring.zero_mul,Semiring.add_zero]
  grind
#print axioms limitGood
end Asym

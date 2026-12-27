import AsymRevScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {F N Y T G A b c J : R}

def reverseMargin (c J F : R) := (3*F)*(3*F*c*(J-6*F))+(3*F)^2

structure Both (b c A J F N Y : R) : Prop extends Choice b c A F N Y where
  safe : 6*F < J
  extra : reverseMargin c J F < N*(c*b*(3*F)*(6*F-A))

theorem chooseF (ha : 0 < A) (cap : A < 1/6) (j : A<J) (gap : A < 6*G) :
    ∃ F, 0 < F ∧ F ≤ G ∧ (6*G < 1/6 → 6*G<J → F=G) ∧ A < 6*F ∧ 6*F < 1/6 ∧ 6*F<J := by
  by_cases h : 6*G < 1/6 ∧ 6*G<J
  · exact ⟨G,by grind,le_refl _,fun _ _ => rfl,gap,h⟩
  obtain ⟨e,p,q,t⟩ := smaller (show 0 < 1/6-A by grind) (show 0 < 6*G-A by grind)
  obtain ⟨u,r,l,k⟩ := smaller p (show 0 < J-A by grind)
  have v := cancel (A+u) (show (0:R)<6 by grind)
  refine ⟨(A+u)/6,?_,?_,fun i j => False.elim (h ⟨i,j⟩),?_,?_,?_⟩
  all_goals grind

theorem choose (hb : 0 < b) (hc : 0 < c) (ha : 0 < A)
    (cap : A < 1/6) (ja : A<J) (gap : A < 6*G) :
    ∃ F N Y, Both b c A J F N Y ∧ F ≤ G ∧ (6*G<1/6 → 6*G<J → F=G) := by
  obtain ⟨F,f,k,h,i,j,t⟩ := chooseF ha cap ja gap
  have m : 0 < 3*F := by grind
  have z := mul_pos (mul_pos (mul_pos hc hb) m) (show 0 < 6*F-A by grind)
  let u := b*(3*F)*((3*F)*(1/6))+c*(3*F)^2
  let v := reverseMargin c J F
  obtain ⟨a,r,s⟩ : ∃ a, u ≤ a ∧ v ≤ a := by
    rcases (show u≤v ∨ v≤u from le_total) with l|l
    · exact ⟨v,l,le_refl _⟩
    exact ⟨u,le_refl _,l⟩
  obtain ⟨N,o,p⟩ := large a m z
  have n := lt_trans m o
  have y := cancel (3*F) n
  exact ⟨F,N,3*F/N,⟨⟨f,n,(mul_lt_mul_iff_of_pos_left n).mp (by rw [y]; grind),
    (mul_lt_mul_iff_of_pos_left n).mp (by rw [y]; grind),y,i,j,lt_of_le_of_lt r p⟩,t,
    lt_of_le_of_lt s p⟩,k,h⟩

theorem limitGood (q : Both w.b w.c w.A w.J F N Y) (T : R) :
    Tests.Good w (profile F N T Y 0) := by
  have m : 0 < 3*F := by have := q.Fpos; grind
  have l := w.unit
  have t := w.hb
  have k := w.hc
  have h := mul_lt_mul_of_pos_right (show w.c<1 by grind) t
  have i := mul_lt_mul_of_pos_right (show w.c*w.b < 1 by grind) m
  have e := mul_lt_mul_of_pos_left i q.Npos
  have a := congrArg (N * ·) q.Yeq
  dsimp only at a
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [profile,p0 q.Fpos] using q.safe
  · have := mul_pos (mul_pos (mul_pos k t) m) w.ha
    simp only [Tests.start,profile,m0,Semiring.zero_mul]
    grind
  · simp only [Tests.stop,Tests.b,profile,m0,d0,n0,Semiring.zero_mul]
    grind
  · simp only [Tests.cap,Tests.b,profile,m0,n0,Semiring.zero_mul]
    grind
  have x := q.extra
  unfold reverseMargin at x
  have v := cancel ((3*F)^2) q.Npos
  simp only [Tests.down,Tests.f,Tests.d,Scaled.V,profile,m0,p0 q.Fpos,n0,d0,
    Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero,q.Yeq]
  rw [show ∀ a b : R, N*(a+(0+b))=N*a+N*b by intros; grind,v]
  calc
    _ = (3*F)*(3*F*w.c*(w.J-6*F))+(3*F)^2-N*(w.c*w.b*(3*F)*(6*F-w.A)) := by grind
    _ < 0 := by grind
#print axioms limitGood
end Asym.Rev

import RegOsc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}
theorem Reg.integral (p : Reg L f) (hc : CompleteUnit R)
    (h : Inside L a) : Integral f a (I f a) := by
  obtain ⟨K,_,z⟩ := p.bound
  have b (x : R) (u : Inside a x) := z x ⟨u.1,le_trans u.2 h.2⟩
  have e : ∃ A, Integral f a A := by
    let v := 0+(a-0)*(-K)
    have l : Lower f a v := Lower.step .start h.1 (fun y u i => (b y ⟨u,i⟩).1)
    have t := l.high (fun y h => (b y h).2)
    obtain ⟨c,u,j⟩ := High.boundedLub hc (fun z => 0 ≤ z ∧ Lower f a (z+v))
      ⟨le_refl _,by rw [show 0+v=v by grind]; exact l⟩
      (show 0 < 1+a*K-v by grind) (by
        rintro z ⟨w,h⟩
        have := h.high (fun y h => (b y h).2)
        exact ⟨w,by grind⟩)
    refine ⟨c+v,?_,?_⟩
    · intro r h
      have := u 0 ⟨le_refl _,by rw [show 0+v=v by grind]; exact l⟩
      by_cases e : v ≤ r
      · have := u (r-v) ⟨by grind,by rw [show r-v+v=r by grind]; exact h⟩
        grind
      grind
    intro r h
    have := j (r-v) (fun y hy => by have := h _ hy.2; grind)
    grind
  
  unfold I
  rw [dif_pos e]
  exact Classical.choose_spec e

theorem Reg.map (p : Reg L f) (hc : CompleteUnit R) : BV L (I f) := by
  obtain ⟨K,_,z⟩ := p.bound
  refine ⟨fun x => K*x,?_⟩
  intro a b l h u
  have := interval (p.integral hc ⟨l,le_trans h u⟩)
    (p.integral hc ⟨le_trans l h,u⟩) l h
    (fun x i j => z x ⟨le_trans l i,le_trans j u⟩)
  grind


theorem Reg.zero (p : Reg L f) (hc : CompleteUnit R) (hl : 0 ≤ L) :
    I f 0=0 := (p.integral hc ⟨le_refl _,hl⟩).zero

theorem Modulus.error (u : Modulus L e f F) (p : Reg L f) (hc : CompleteUnit R)
    (l : 0 ≤ a) (m : a ≤ b) (r : b ≤ L) :
    -((b-a)*(F b-F a+e)) ≤ I f b-I f a-(b-a)*f a ∧
    I f b-I f a-(b-a)*f a ≤ (b-a)*(F b-F a+e) := by
  have := interval (s:=f a-(F b-F a+e)) (t:=f a+(F b-F a+e))
    (p.integral hc ⟨l,le_trans m r⟩) (p.integral hc ⟨le_trans l m,r⟩) l m
    (by intro x z w
        have := u.diff a x l z (le_trans w r)
        have := u.inc x b (le_trans l z) w r
        grind)
  grind

/-- Remove an error which can be made arbitrarily small. -/
theorem tight (hk : 0 < K) (p : ∀ e, 0 < e → x ≤ y+e*K) : x ≤ y := by
  by_cases l : x ≤ y
  · exact l
  obtain ⟨e,h,t⟩ := splitTol (show 0 < x-y by grind) (show 0 < K+1 by grind)
  have := p e h
  grind

#print axioms Reg.map
end Short.RI

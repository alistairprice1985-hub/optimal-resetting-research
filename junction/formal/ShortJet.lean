import ShortCalculus
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

variable {f g : R → R}

theorem D.ofJet (q : ∀ x : R, 0 ≤ x →
    ∃ s : R, 0 < s ∧ ∃ w : Fn R, Bdd w ∧ ∀ h, -s < h → h < s → 0 ≤ x+h →
    f (x+h)= f x + h*(g x+h*w 0 h)) : D f g := by
  classical
  let F := fun u : R => if u < 1 then f 0+(u-1)*g 0 else f (u-1)
  let G := fun u : R => if u < 1 then g 0 else g (u-1)
  refine ⟨F,G,?_,?_⟩
  · intro x hx
    by_cases h : x < 1
    · refine ⟨1-x,by grind,_,Bdd.const 0,?_⟩
      intro t l u
      simp only [F,G,if_pos h,if_pos (show x+t<1 by grind)]
      grind
    obtain ⟨s,t,w,b,p⟩ := q (x-1) (by grind)
    by_cases h1 : x=1
    · subst x
      let v : Fn R := fun a y => if y < 0 then 0 else w a y
      have vb : Bdd v := by
        obtain ⟨C,c,j⟩ := b
        refine ⟨C,c,?_⟩
        intro a y i k m n
        have := j a y i k m n
        unfold v
        split <;> grind
      refine ⟨s,t,v,vb,?_⟩
      intro y l u
      unfold F G v
      by_cases ny : y < 0
      · simp only [if_pos (show 1+y<1 by grind),if_neg h,if_pos ny,
          show (1:R)-1=0 by grind]
        grind
      · simp only [if_neg (show ¬1+y<1 by grind),if_neg h,if_neg ny,
          show (1:R)+y-1=1-1+y by grind]
        exact p y l u (by grind)
    obtain ⟨d,hd,i,j⟩ := smaller t (show 0 < x-1 by grind)
    refine ⟨d,hd,w,b,?_⟩
    intro y l u
    simp only [F,G,if_neg h,if_neg (show ¬x+y<1 by grind),show x+y-1=x-1+y by grind]
    exact p y (by grind) (by grind) (by grind)
  · intro x hx
    simp only [F,G,if_neg (show ¬x+1<1 by grind),show x+1-1=x by grind]
    grind

#print axioms D.ofJet
end Short

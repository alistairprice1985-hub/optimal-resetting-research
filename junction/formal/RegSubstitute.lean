import RegBeta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K)

theorem transfer (d : Pr L F f) (q : Reg p.mass g)
    (h : ∀ t, Inside L t → f t=w t*g (I w t)) :
    Pr p.mass (fun x => F (p.space x)) g := by
  have hc := p.complete
  have e := Pr.primitive p.speed.variation hc
  have r (a b : R) (ha : Inside p.mass a) (hb : Inside p.mass b) (t : R)
      (l : p.space a ≤ t) (u : t ≤ p.space b) :
      Inside L t ∧ a ≤ I w t ∧ I w t ≤ b := by
    obtain ⟨i,j⟩ := p.spec ha
    obtain ⟨k,m⟩ := p.spec hb
    have v : Inside L t := ⟨le_trans i.1 l,le_trans u k.2⟩
    have := p.run i v l
    have := p.run v k u
    exact ⟨v,by grind,by grind⟩
  apply integrate hc q
  · intro a b u i j k m
    have v : Inside p.mass a := ⟨i,le_trans j k⟩
    have y : Inside p.mass b := ⟨le_trans i j,k⟩
    have t := (e.scale hc u).compare d hc (p.spec v).1.1 (p.inc v y j)
      (p.spec y).1.2 (by
        intro t l n
        obtain ⟨c,x,z⟩ := r _ _ v y t l n
        rw [h t c]
        have := mul_le_mul_of_nonneg_left (m _ x z) (p.nn t c)
        grind)
    rw [(p.spec v).2,(p.spec y).2] at t
    grind
  intro a b u i j k m
  have v : Inside p.mass a := ⟨i,le_trans j k⟩
  have y : Inside p.mass b := ⟨le_trans i j,k⟩
  have t := d.compare (e.scale hc u) hc (p.spec v).1.1 (p.inc v y j)
    (p.spec y).1.2 (by
      intro t l n
      obtain ⟨c,x,z⟩ := r _ _ v y t l n
      rw [h t c]
      have := mul_le_mul_of_nonneg_left (m _ x z) (p.nn t c)
      grind)
  rw [(p.spec v).2,(p.spec y).2] at t
  grind

/-- Differentiation with respect to cumulative mass, in integrated form. -/
theorem substitute (d : Pr L F f) :
    Pr p.mass (fun x => F (p.space x)) (fun x => p.beta x*f (p.space x)) := by
  apply p.transfer d (p.betaReg.mul (p.back d.ok))
  intro t ht
  unfold wt
  simp only [p.right ht,←Semiring.mul_assoc,p.betaInv ht,Semiring.one_mul]

#print axioms substitute
end Segment

end Short.RI

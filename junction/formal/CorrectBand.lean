import CorrectTrace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol
namespace Barrier
variable {r y z t x l k K L a b : R} {w f g F : R → R}
namespace Trace
variable (p : Trace w L K r f g)
include p
theorem upper (h : Inside L x) (kp : 0<k) (sq : k^2=K*r) : -g x≤k*f x := by
  obtain ⟨u,j,v⟩ := p.edge.second
  have hc := p.d.complete
  have eq := rise hc ((j.product j hc).minus
    ((p.edge.first.product p.edge.first hc).scale hc (K*r)) hc) h.1 h.2 (le_refl _) (by
      intro t a b
      have ht : Inside L t := ⟨le_trans h.1 a,b⟩
      have e := mul_nonneg (mul_nonneg p.rp (p.positive ht))
        (mul_nonneg (show 0≤K-w t by have := p.d.upper t ht;grind) (show 0≤ -g t by have := p.neg ht;grind))
      unfold flux
      rw [v t ht]; grind)
  rw [p.endpt,←sq] at eq
  have l := sq_nonneg (a:=k*f L)
  have z := mul_nonneg (le_of_lt kp) (p.positive h)
  by_cases e : k*f x< -g x
  · have := mul_pos (show 0< -g x-k*f x by grind) (show 0< -g x+k*f x by grind)
    grind
  grind

theorem interface (hy : 0≤y) (yz : y≤z) (zl : z≤L) (kp : 0<k) (sq : k^2=K*r)
    (band : ∀ t, y<t → t<z → w t=K) :
    k*f y≤ -g y+k*f z ∧ (z-y)*(k^2*f z)≤ -g y := by
  obtain ⟨u,j,v⟩ := p.edge.second
  have hc := p.d.complete
  have q : Inside L y := ⟨hy,le_trans yz zl⟩
  have h : Inside L z := ⟨le_trans hy yz,zl⟩
  constructor
  · have eq := riseOpen hc (((p.edge.first.product p.edge.first hc).scale hc (K*r)).minus
      (j.product j hc) hc) hy yz zl (by
        intro t a b
        have ht : Inside L t := ⟨by grind,by grind⟩
        unfold flux
        rw [v t ht,band t a b];grind)
    rw [←sq] at eq
    have z0 := mul_nonneg (le_of_lt kp) (p.positive h)
    have y0 := mul_nonneg (le_of_lt kp) (p.positive q)
    have gn : 0≤ -g y := by have := p.neg q;grind
    have := mul_nonneg gn z0
    have := sq_nonneg (a:=g z)
    by_cases e : -g y+k*f z<k*f y
    · have := mul_pos (show 0<k*f y-(-g y+k*f z) by grind)
        (show 0<k*f y+(-g y+k*f z) by grind)
      grind
    grind
  have eq := riseOpen hc (j.minus ((Pr.ident hc).scale hc (k^2*f z)) hc) hy yz zl (by
    intro t a b
    have ht : Inside L t := ⟨by grind,by grind⟩
    have := mul_le_mul_of_nonneg_left (p.down ht.1 (le_of_lt b) zl) (sq_nonneg (a:=k))
    rw [v t ht,band t a b]
    rw [sq] at this ⊢
    grind)
  have := p.neg h
  grind

theorem light (hy : Inside L y) (gap : ∀ t, 0<t → t<y → w t=1) : g y-g 0≤y*r := by
  obtain ⟨u,j,v⟩ := p.edge.second
  have hc := p.d.complete
  have := riseOpen hc (((Pr.ident hc).scale hc r).minus j hc) (le_refl _) hy.1 hy.2 (by
    intro t a b
    have ht : Inside L t := ⟨by grind,by have := hy.2;grind⟩
    have m := mul_le_mul_of_nonneg_left (p.down (le_refl _) ht.1 ht.2) p.rp
    rw [p.origin] at m
    rw [v t ht,gap t a b];grind)
  grind
#print axioms upper
#print axioms interface
end Trace
end Barrier
end Correct

import VolTrace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x : R}
open Short.Vol
variable {r L : R} {f g : R → R} {C S : R → R → R} {u v h k : R → R}

theorem reciprocal (hc : CompleteUnit R) (c : Trace (fun _ => 1) L r f g)
    (s : Trace (fun _ => 1) L r u v) (cz : f 0=1) (sz : u 0=0)
    (dz : g 0=0) (ez : v 0=1) (hx : Short.Vol.Inside L x) :
    f x=v x ∧ g x=r*u x ∧ f x*f x-r*u x*u x=1 := by
  obtain ⟨_,j,e⟩ := c.second
  obtain ⟨_,i,l⟩ := s.second
  have w := c.wronskian hc s hx
  rw [cz,sz,dz,ez] at w
  have t : g x*v x-r*(f x*u x)=0 := by
    apply sameD hc ((j.mul i).sub (scaled r (c.first.mul s.first))) (Short.D.const _) _ _ x hx
    · simp only [scale]; rw [dz,sz]; grind
    intro y hy
    unfold scale
    rw [e y hy,l y hy]
    grind
  have m : v x*v x-r*(u x*u x)=1 := by
    apply sameD hc ((i.mul i).sub (scaled r (s.first.mul s.first))) (Short.D.const _) _ _ x hx
    · simp only [scale]; rw [ez,sz]; grind
    intro y hy
    unfold scale
    rw [l y hy]
    grind
  grind

theorem translated (hc : CompleteUnit R) (hr : 0 ≤ r)
    (p : Transfer 1 (fun _ => 1) C S) (hx : 0 ≤ x) (sum : x+x=1) :
    C r 1=1+2*r*S r x*S r x ∧ S r 1=2*C r x*S r x := by
  obtain ⟨m,n,c,s,a,b,i,j⟩ := p.traces hr
  obtain ⟨k,l,w⟩ := reciprocal hc c s a b i j (show Short.Vol.Inside 1 x from ⟨hx,by grind⟩)
  have h : x ≤ 1 := by grind
  have left := c.restrict h
  have right := s.restrict h
  have u := (c.shift hx sum).wronskian hc left (endpoint hx)
  have v := (c.shift hx sum).wronskian hc right (endpoint hx)
  have e := (s.shift hx sum).wronskian hc left (endpoint hx)
  have t := (s.shift hx sum).wronskian hc right (endpoint hx)
  simp only [sum,show x+0=x by grind,a,b,i,j,l,←k] at u v e t
  grind

#print axioms translated
end Band

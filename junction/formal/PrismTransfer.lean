import PrismLoad
import PrismPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem balance {C S E D c₁ s₁ P g h i j m : R} (hr : 0<r)
    (f : h=C+S*g) (d : i=E+D*g) (z : 1+r*m=c₁*h+s₁*j)
    (l : g=r*x) (u : j-i=r*y*h) (v : c₁*C+s₁*E=1+r*P) :
    m=P+(c₁*S+s₁*D)*x+(C*s₁+S*s₁*(r*x))*y := by
  have a : j=i+r*y*h := by grind
  rw [a,d,f,l] at z
  have k : r*m=r*(P+(c₁*S+s₁*D)*x+(C*s₁+S*s₁*(r*x))*y) := by grind
  have := congrArg (fun t => r⁻¹*t) k
  have := Field.inv_mul_cancel (show r≠0 by grind)
  grind

theorem transfer (h : Solution w₀ w₁ w₂ b c d e K m)
    (p : Frame b w₀ T₁ φ₁) (q : Frame c (fun t => w₀ (b+t)) T₂ φ₂)
    (a : Load d K w₁ U) (z : Load e K w₂ V)
    (hr : 0<r) (l : (High.fullC (T₁ r) (T₂ r)).v=1+r*(P r).v) :
    m 0 r = (YLow.mean r (P r) (High.fullS (T₁ r) (T₂ r))
      (High.via (T₁ r) (T₂ r)) (High.both (T₁ r) (T₂ r)) (U r) (V r)).v := by
  have t := Tree.map (e:=0) (s:=1) (q:=r) (h.1.expected _ hr) (by grind)
  rw [show 1+r*0=1 by grind] at t
  obtain ⟨f,g,i,j,x,y,F,G,I,J,H⟩ := t
  obtain ⟨u,v⟩ := forward (p.basis r hr) x p.density hr
  have w := (forward (q.basis r hr) y q.density hr).1
  rw [F,Semiring.mul_one] at u v
  rw [I,G] at w
  have t := a.force _ _ _ hr J
  rw [Semiring.mul_one] at t
  exact balance (x:=(U r).v) (y:=(V r).v) (P:=(P r).v)
    hr u v w t (z.force _ _ _ hr H) l

theorem transferJets (hc : CompleteUnit R) (h : Solution w₀ w₁ w₂ b c d e K m)
    (p : Frame b w₀ T₁ φ₁) (q : Frame c (fun t => w₀ (b+t)) T₂ φ₂)
    (a : Load d K w₁ U) (z : Load e K w₂ V)
    (j : JetCurve P)
    (l : ∀ r,0<r → (High.fullC (T₁ r) (T₂ r)).v=1+r*(P r).v) (hr : 0<r) :
    Bridge.jet m r = YLow.mean r (P r) (High.fullS (T₁ r) (T₂ r))
      (High.via (T₁ r) (T₂ r)) (High.both (T₁ r) (T₂ r)) (U r) (V r) := by
  have S := ((q.C hc).mul (p.S hc)).add ((q.S hc).mul p.back)
  have via := (p.C hc).mul (q.S hc)
  have both := (p.S hc).mul (q.S hc)
  have g := (j.add (S.mul a.curve)).add
    ((via.add (both.mul (rateCurve.mul a.curve))).mul z.curve)
  exact (curveJet (h.2 2)).agree g (fun _ ht => transfer h p q a z ht (l _ ht)) hr

#print axioms transferJets

end Prism

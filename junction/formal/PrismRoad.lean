import PrismRoute
import PrismGates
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

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {L₁ L₂ : Bridge.Curve R}

theorem Frame.extend (p : Frame L ρ T φ) (hc : CompleteUnit R) :
    ∃ f g : Map R, Continuation (fun t => (T t).C) f ∧ Continuation (fun t => (T t).S) g := by
  obtain ⟨_,_,q⟩ := regPair hc p.length p.density
  exact ⟨_,_,lift hc (q.cos.entire (endpoint p.length)) (p.cos hc p.density),
    lift hc (q.sin.entire (endpoint p.length)) (p.sin hc p.density)⟩

theorem routes (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (hk : 0<K) (hr : 0<r) (eq : 2*(φ₁ r+φ₂ r)=3) :
    ∃ P' S' V' W' : Bridge.Curve R, Route K 1 r P P' ∧
      Route K K r (fun t => (T t).S) S' ∧
      Route K K r (fun t => High.via (T₁ t) (T₂ t)) V' ∧
      Route K K r (fun t => High.both (T₁ t) (T₂ t)) W' := by
  obtain ⟨p,g,u,v⟩ := p₀.gates hc hr eq
  obtain ⟨_,_,q⟩ := regPair hc p₀.path.length p₀.path.density
  have f := lift hc (q.cos.entire (endpoint p₀.path.length)).offset (p₀.offset hc p₀.path.density)
  obtain ⟨_,_,_,s⟩ := p₀.path.extend hc
  obtain ⟨_,_,x,y⟩ := p₀.first.extend hc
  obtain ⟨_,_,_,z⟩ := p₀.second.extend hc
  obtain ⟨P',a⟩ := route f hk zero_le_one hr p
  obtain ⟨S',b⟩ := route s hk (le_of_lt hk) hr g
  obtain ⟨V',c⟩ := route (x.times z) hk (le_of_lt hk) hr u
  obtain ⟨W',d⟩ := route (y.times z) hk (le_of_lt hk) hr v
  exact ⟨P',S',V',W',a,b,c,d⟩

/-- One adjunction point. The nonempty case comes from the Green operator. -/
structure Modal (K r : R) (n : Nat) (U : R → Jet R) (p : Arm R) : Prop where
  modes : Modes (K*r) p
  tails : ∃ T, Tails p (K*r) (n+3) T
  axis : ∀ t,0<t → p.response (real (K*t))=real (K⁻¹*(U t).v)
  value : p.jet.v=K⁻¹*(U r).v

theorem quantities (hk : 0<K) (p s v w x y r : R) :
    1*p+K*s*(K⁻¹*x)+K*v*(K⁻¹*y)+K*w*(K*r*(K⁻¹*x)*(K⁻¹*y)) =
      p+s*x+(v+w*(r*x))*y := by
  have h := Field.mul_inv_cancel (show K≠0 by grind)
  have q : K*K*(K⁻¹*K⁻¹)=1 := by
    rw [show K*K*(K⁻¹*K⁻¹)=(K*K⁻¹)*(K*K⁻¹) by grind,h]; grind
  grind

#print axioms routes

end Prism

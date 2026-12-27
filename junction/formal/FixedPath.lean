import FixedPathGrowth

/-! Absolute growth of the offset does not control growth after subtracting
its constant term. Recover the latter from the second iterate of the
positive Volterra operator for the original path. This also avoids division
by the offset remainder, which may be small. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r t s u v A B K L : R} {n : Nat}
variable {ρ F G f g w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P : R → Jet R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem Wave.fixedVolterra (p : Wave L s ρ 1 0 F f)
    (hc : CompleteUnit R) (v : Density L ρ) :
    ∀ x, Inside L x → F x=mono 0 x+s*(kernel hc v).op.T F x := by
  have j := v.variation.mul (p.ode.value.reg hc)
  have d := p.ode.deriv.eq hc (j.scale s) (by intro x _; unfold wt; grind)
  have h : ∀ x, Inside L x → f x=s*I (wt ρ F) x := by
    intro x i
    rw [d.eqn _ i,p.slope,j.scaleI hc s i]; grind
  have z := ofBV (j.map hc)
  have w := p.ode.value.eq hc (z.scale s) h
  intro x i
  rw [w.eqn _ i,p.value,z.scaleI hc s i,mono,Semiring.pow_zero]
  rfl

/-- The two constants on the left are the physical offset at rate s and
its Taylor constant at rate zero, respectively. -/
theorem Wave.fixedRemainder (p : Wave L s ρ 1 0 F f)
    (hc : CompleteUnit R) (v : Density L ρ) (l : 0≤L) (sp : 0<s)
    (a : F L=1+s*x) (b : y=(kernel hc v).op.T (mono 0) L) :
    x-y=s*iter (kernel hc v).op F 2 L := by
  let κ := (kernel hc v).op
  have r := p.fixedVolterra hc v
  have q : κ.good F := p.ode.value.reg hc
  have h := r L (endpoint l)
  rw [a,mono,Semiring.pow_zero] at h
  have d : x=κ.T F L := by
    change 1+s*x=1+s*κ.T F L at h
    have := Field.inv_mul_cancel (show s≠0 by grind)
    grind
  have u := κ.linear q (κ.poly 0) (κ.maps q) r L (endpoint l)
  change y=κ.T (mono 0) L at b
  change x-y=s*κ.T (κ.T F) L
  grind

/-- Wronskian comparison localizes an endpoint bound to all prefixes.
Positivity then lifts that bound through any number of Volterra iterations. -/
theorem fixedPrefix (p : Wave L s ρ 1 0 F f) (q : Wave L u ρ 1 0 G g)
    (hc : CompleteUnit R) (v : Density L ρ) (l : 0<L) (sp : 0<s) (su : s≤u)
    (x : 0<F L) (z : G L≤B*F L) (n : Nat) :
    Below L (iter (kernel hc v).op G n)
      (Short.Vol.scale B (iter (kernel hc v).op F n)) := by
  apply Short.Vol.estimate (op:=(kernel hc v).op)
    (q.ode.value.reg hc) (p.ode.value.reg hc) _ n
  intro y j
  have h := normalized p q hc v l sp su zero_le_one j
  have k := mul_le_mul_of_nonneg_right z (p.sign y j)
  apply (mul_le_mul_iff_of_pos_left x).mp
  unfold Short.Vol.scale
  grind

theorem fixedRemainderArithmetic (sp : 0<s) (up : 0<u) (big : 16≤A) (rel : u≤A*s)
    (f : 0≤x) (g : 0≤y) (h : y≤A^21*x) : u*y≤A^100*(s*x) := by
  have z := YLow.product (le_of_lt up) g rel h
  apply fixedRaise (n:=22) (by grind) (mul_nonneg (le_of_lt sp) f) _ (by omega)
  rw [show 22=21+1 by omega,Semiring.pow_succ]
  grind

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.fixedOffset (hc : CompleteUnit R)
    (sp : 0<s) (up : 0<u) (big : 16≤A) (rel : u≤A*s)
    (j : (T u).C.v≤A^21*(T s).C.v) :
    (P u).v-(P 0).v≤A^100*((P s).v-(P 0).v) := by
  let v := p₀.path.density
  let κ := (kernel hc v).op
  have a := p₀.offset hc v
  by_cases su : s≤u
  · have h := (p₀.path.launch hc zero_lt_one).1
    have C t (ht : 0<t) : (T t).C.v=1+t*(P t).v :=
      (combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path ht).1.trans
        (p₀.law t ht).2.1
    obtain ⟨F,f,p,z⟩ := h.wave s sp
    obtain ⟨G,g,q,w⟩ := h.wave u up
    have base : (P 0).v=κ.T (mono 0) 1 := a.at0.1
    have i := p.fixedRemainder hc v zero_le_one sp (z.trans (C s sp)) base
    have k := q.fixedRemainder hc v zero_le_one up (w.trans (C u up)) base
    have x : 0<F 1 := by rw [z]; exact h.pos _ sp
    have d : G 1≤A^21*F 1 := by rw [w,z]; exact j
    have m := fixedPrefix p q hc v zero_lt_one sp su x d 2 1 (endpoint zero_le_one)
    rw [k,i]
    exact fixedRemainderArithmetic sp up big rel
      (Short.Vol.nn (op:=κ) (p.ode.value.reg hc) p.sign 2 _ (endpoint zero_le_one))
      (Short.Vol.nn (op:=κ) (q.ode.value.reg hc) q.sign 2 _ (endpoint zero_le_one)) m
  have z : ∀ i, 0≤Short.Taylor.shift (coeff κ (mono 0) 1) i :=
    fun i => Short.Vol.nn (κ.poly 0) (powerNN 1 0) (i+1) _ (endpoint zero_le_one)
  have m := seriesMono a z (le_of_lt up) (show u≤s by grind)
  have k := seriesMono a z (le_refl _) (le_of_lt sp)
  apply fixedRaise (n:=0) (by grind) (by grind) _ (by omega)
  rw [Semiring.pow_zero]; grind

/-- Relative bounds for the four path factors at the crossing scale.
The anchor s need not obey a small-rate hypothesis of the form K*s ≤ c. -/
theorem Physical.fixedPath (hc : CompleteUnit R) (_k : 1≤K) (hr : 0<r)
    (eq : 2*(φ₁ r+φ₂ r)=3) (sp : 0<s) (sr : s≤r) (up : 0<u) (ub : u≤4*r)
    (big : 16≤A) (rel : u≤A*s) :
    (P u).v-(P 0).v≤A^100*((P s).v-(P 0).v) ∧
    (T u).S.v≤A^100*(T s).S.v ∧
    (High.via (T₁ u) (T₂ u)).v≤A^100*(High.via (T₁ s) (T₂ s)).v ∧
    (High.both (T₁ u) (T₂ u)).v≤A^100*(High.both (T₁ s) (T₂ s)).v := by
  have v : u≤9*r := by grind
  obtain ⟨c,g⟩ := p₀.fixedMain hc hr eq sp sr up v big rel
  exact ⟨p₀.fixedOffset hc sp up big rel c,g,p₀.fixedSplit hc hr eq sp sr up v big rel⟩

#print axioms Physical.fixedPath

end Prism

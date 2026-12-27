import PrismArc

/-! Relative growth for the transfer factors before and just past the crossing.
The endpoint and both subsegments are estimated separately. There is no
lower bound on the length of the first subsegment, which may vanish. -/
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

theorem fixedRaise (h : 1≤A) (g : 0≤x) (l : y≤A^n*x) (i : n≤100) :
    y≤A^100*x :=
  le_trans l (mul_le_mul_of_nonneg_right (High.pow_mono h i) g)

theorem fixedCoefficient (big : 16≤A) :
    2^68*A^4≤A^21 := by
  have v := DiskProof.powWeak (show (0:R)≤16 by grind) big 17
  rw [show (16:R)=2^4 by grind, Moments.pow_mul_exp] at v
  rw [show 21=17+4 by omega,Semiring.pow_add]
  exact mul_le_mul_of_nonneg_right v (High.pow_nn (show 0≤A by grind) 4)

theorem Frame.fixedGrowth (p : Frame L ρ T φ) (hc : CompleteUnit R) (hr : 0<r)
    (sp : 0<s) (sr : s≤r)
    (g : High.AtMost r a (T r).C) (h : High.AtMost r b (T r).S)
    (i : a≤4) (j : b≤4)
    (up : 0<u) (ub : u≤9*r) (big : 16≤A) (rel : u≤A*s) :
    (T u).C.v≤A^21*(T s).C.v ∧ (T u).S.v≤A^21*(T s).S.v := by
  obtain ⟨_,_,d⟩ := regPair hc p.length p.density
  obtain ⟨x,y⟩ := p.profiles hc
  have a₁ : 1≤A := by grind
  have cs : 0≤(T s).C.v := x.sign s sp
  have ss : 0≤(T s).S.v := y.sign s sp
  have l := weightedGrowth hc (d.cos.entire (endpoint p.length)) (p.cos hc p.density)
    x hr sp sr g i cs (by grind) (le_of_lt up) ub a₁ rel
  have v := weightedGrowth hc (d.sin.entire (endpoint p.length)) (p.sin hc p.density)
    y hr sp sr h j ss (by grind) (le_of_lt up) ub a₁ rel
  exact ⟨le_trans l (mul_le_mul_of_nonneg_right (fixedCoefficient big) cs),
         le_trans v (mul_le_mul_of_nonneg_right (fixedCoefficient big) ss)⟩

theorem fixedPair (big : 16≤A) (i : 0≤x) (j : 0≤y) (k : 0≤z) (l : 0≤v)
    (a : x≤A^21*z) (b : y≤A^21*v) :
    x*y≤A^100*(z*v) := by
  have c := YLow.product i j a b
  apply fixedRaise (n:=42) (by grind) (mul_nonneg k l) _ (by omega)
  rw [show 42=21+21 by omega,Semiring.pow_add]
  grind

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.fixedMain (hc : CompleteUnit R) (hr : 0<r)
    (eq : 2*(φ₁ r+φ₂ r)=3) (sp : 0<s) (sr : s≤r) (up : 0<u) (ub : u≤9*r)
    (big : 16≤A) (rel : u≤A*s) :
    (T u).C.v≤A^21*(T s).C.v ∧ (T u).S.v≤A^100*(T s).S.v := by
  have p := High.path (le_of_lt hr) (p₀.first.valid hc hr) (p₀.second.valid hc hr)
  obtain ⟨m,n,z⟩ := combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path hr
  have h : High.AtMost r (φ₁ r+φ₂ r+2) (T r).C := by
    unfold High.AtMost; rw [m,n]; exact p.cu
  have j : High.AtMost r (φ₁ r+φ₂ r+1) (T r).S := by
    rw [z]; exact p.su
  obtain ⟨f,g⟩ := p₀.path.fixedGrowth hc hr sp sr h j (by grind) (by grind) up ub big rel
  exact ⟨f, fixedRaise (by grind) ((p₀.path.profiles hc).2.sign s sp) g (by omega)⟩

theorem Physical.fixedSplit (hc : CompleteUnit R) (hr : 0<r)
    (eq : 2*(φ₁ r+φ₂ r)=3) (sp : 0<s) (sr : s≤r) (up : 0<u) (ub : u≤9*r)
    (big : 16≤A) (rel : u≤A*s) :
    (High.via (T₁ u) (T₂ u)).v≤A^100*(High.via (T₁ s) (T₂ s)).v ∧
    (High.both (T₁ u) (T₂ u)).v≤A^100*(High.both (T₁ s) (T₂ s)).v := by
  have := p₀.first.nonneg hc hr
  have := p₀.second.nonneg hc hr
  have l := (p₀.first.valid hc hr).bounds (le_of_lt hr)
  have v := (p₀.second.valid hc hr).bounds (le_of_lt hr)
  obtain ⟨i,j⟩ := p₀.first.fixedGrowth hc hr sp sr l.chi l.shi
    (by grind) (by grind) up ub big rel
  have h := (p₀.second.fixedGrowth hc hr sp sr v.chi v.shi
    (by grind) (by grind) up ub big rel).2
  obtain ⟨x,y⟩ := p₀.first.profiles hc
  have z := (p₀.second.profiles hc).2
  exact ⟨fixedPair big (x.sign _ up) (z.sign _ up) (x.sign _ sp) (z.sign _ sp) i h,
         fixedPair big (y.sign _ up) (z.sign _ up) (y.sign _ sp) (z.sign _ sp) j h⟩

#print axioms Physical.fixedMain
#print axioms Physical.fixedSplit

end Prism

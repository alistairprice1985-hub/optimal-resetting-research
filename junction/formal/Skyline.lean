import SkylineFormula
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
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem Frame.atPositive (p : Frame L ρ T φ) (hc : CompleteUnit R) (i : 0<t) :
    0<(T t).C.v := by
  by_cases a : L=0
  · rw [(p.point a t i).2]; exact zero_lt_one
  exact ((p.basis _ i).positive hc p.density (by have := p.length; grind) i).1

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀


/-- Scale the four path transfers below the crossing, retaining their
    positive real-axis values and a common bound on a ninefold disk. -/
theorem Physical.skyline (hc : CompleteUnit R) (hk : 1≤K) (hr : 0<r)
    (eq : 2*(φ₁ r+φ₂ r)=3) (h : 0<δ) (l : 32*δ≤K*r) :
    ∃ p s v w : Map R, Sky δ p ∧ Sky δ s ∧ Sky δ v ∧ Sky δ w ∧
      0<(p (real (32*δ))).re ∧ 0<(s (real (32*δ))).re ∧
      0<(v (real (32*δ))).re ∧ 0≤(w (real (32*δ))).re ∧
      (32*δ)*m 0 (K⁻¹*(32*δ))≤K*r*m 0 r ∧
      Formula K m U V p s v w ∧ Formula K m V U p v s w := by
  have k : 0<K := by grind
  have i := inv_pos_iff.mpr k
  have d : 0<32*δ := by grind
  have t := mul_pos i d
  have y := mul_le_mul_of_nonneg_left l (le_of_lt i)
  rw [←Semiring.mul_assoc K⁻¹ K r,Field.inv_mul_cancel (show K≠0 by grind),Semiring.one_mul] at y
  have a := p₀.first.nonneg hc hr
  have b := p₀.second.nonneg hc hr
  have u := p₀.first.elastic hc t y (by grind)
  have z := p₀.second.elastic hc t y (by grind)
  obtain ⟨q₁,q₂,q₃,q₄⟩ := p₀.belowGates hc t (by grind)
  obtain ⟨_,_,q⟩ := regPair hc p₀.path.length p₀.path.density
  have φ := (q.cos.entire (endpoint p₀.path.length)).offset
  have F : Line P (extension hc φ) := ⟨lift hc φ (p₀.offset hc p₀.path.density),flatAxis hc φ⟩
  obtain ⟨_,_,_,G⟩ := p₀.path.line hc
  obtain ⟨_,_,X,Y⟩ := p₀.first.line hc
  obtain ⟨_,_,_,Z⟩ := p₀.second.line hc
  obtain ⟨p,p',fp⟩ := F.sky k zero_le_one h q₁
  obtain ⟨s,s',fs⟩ := G.sky k (le_of_lt k) h q₂
  obtain ⟨v,v',fv⟩ := (X.times Z).sky k (le_of_lt k) h q₃
  obtain ⟨w,w',fw⟩ := (Y.times Z).sky k (le_of_lt k) h q₄
  have g := p₀.skyFormula hc k fp fs fv fw
  refine ⟨p,s,v,w,p',s',v',w',?_,?_,?_,?_,?_,g,g.swap⟩
  · rw [fp _ d,Semiring.one_mul]; exact (p₀.law _ t).1
  · rw [fs _ d]; exact mul_pos k (p₀.path.sinPos hc zero_lt_one t)
  · rw [fv _ d]
    exact mul_pos k (mul_pos (p₀.first.atPositive hc t)
      (p₀.second.sinPos hc p₀.solution.1.lengths.2.1 t))
  · rw [fw _ d]; exact mul_nonneg (le_of_lt k) ((Y.times Z).nn _ (le_of_lt t))
  have j := mul_le_mul_of_nonneg_left (p₀.rising hc k t y F G (X.times Z) (Y.times Z)) (le_of_lt k)
  rw [←Semiring.mul_assoc,←Semiring.mul_assoc K K⁻¹,Field.mul_inv_cancel (show K≠0 by grind),
    Semiring.one_mul,←Semiring.mul_assoc K r] at j
  exact j

#print axioms Physical.skyline

end Prism

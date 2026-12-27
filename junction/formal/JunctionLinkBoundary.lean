import JunctionLinkArm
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
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

variable {C S A' B' : R → R → R} {T W : R → Jet R}
variable {σ : Density 1 w₀}
theorem originMean (hc : CompleteUnit R) (speed : Density 1 w₀)
    (d₁ : EndData d w₁ X₁) (d₂ : EndData e w₂ X₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    Mean w₀ w₁ w₂ b c d e 0 (I (I w₀) 1+(X₁ 0).v+c*(X₂ 0).v) := by
  have p := noClock hc speed.variation 0 (X₁ 0).v
  have q := (p.shift hb unit).linear (X₂ 0).v
  refine ⟨_,_,_,_,p.trim (b:=b) (by grind),q,?_,?_,?_,?_,?_⟩
  · rw [initial hc speed.variation zero_le_one]; grind
  · rw [show b+0=b by grind]; grind
  · rw [unit]; grind
  · rw [speed.variation.zero hc zero_le_one,show (X₁ 0).v+0=(X₁ 0).v by grind]
    exact d₁.basal 0
  · rw [show b+0=b by grind,show (X₁ 0).v+I w₀ b+(X₂ 0).v-((X₁ 0).v+I w₀ b)=(X₂ 0).v by grind]
    exact d₂.basal _

theorem kills (_hc : CompleteUnit R) (speed : Density 1 w₀)
    (d₁ : EndData d w₁ X₁) (d₂ : EndData e w₂ X₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (z : Tree w₀ w₁ w₂ b c d e r 0 0 t) : t=0 := by
  obtain ⟨f,g,u,v,i,j,a,k,o,p,q⟩ := z
  have l := i.vanish (speed.restrict (show b ≤ 1 by grind)) hr a
    (d₁.flux _ hr _ p) (endpoint hb)
  rw [l.1] at k q
  have v0 : v 0=0 := by
    have := d₂.flux _ hr _ q
    obtain ⟨_,_⟩ := l
    grind
  exact o.symm.trans (j.vanish (regSuffix speed hb unit) hr k v0 (endpoint (le_of_lt hl))).1

theorem only (hc : CompleteUnit R) (speed : Density 1 w₀)
    (d₁ : EndData d w₁ X₁) (d₂ : EndData e w₂ X₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (p : Mean w₀ w₁ w₂ b c d e r x) (q : Mean w₀ w₁ w₂ b c d e r y) : x=y := by
  have z := Tree.sub p q
  rw [show (0:R)-0=0 by grind] at z
  have := kills hc speed d₁ d₂ hb hl unit hr z
  grind

theorem positiveMean (p : EndData d w₁ X₁) (q : EndData e w₂ X₂)
    (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (h : Path b c (kernel hc σ) (kernel hc (regSuffix σ hb unit)) C S A' B')
    (z : Matches b c C S B' P T V W) (hr : 0 < r) :
    Mean w₀ w₁ w₂ b c d e r (val (profile P T V W X₁ X₂) r) := by
  have l := le_of_lt hr
  obtain ⟨u,v,a,j,t,i,k,m⟩ := frame zero_le_one h.full l
  obtain ⟨_,g,_,o,_,o₀,_,o₁⟩ := frame (le_of_lt hl) h.suffix l
  let α := r*(X₁ r).v
  let β := r*(X₂ r).v*(C r b+α*S r b)
  have left := a.add j α
  have right := (left.shift hb unit).add o β
  apply convertMean hr
  rw [z.bvTarget l]
  refine ⟨_,_,_,_,left.trim (b:=b) (by grind),right,?_,?_,?_,?_,?_⟩
  · rw [t,i]; grind
  · rw [Semiring.add_zero,o₀]; grind
  · rw [unit]
  · rw [k,m,show 0+α*1=r*(X₁ r).v*1 by unfold α; grind]
    exact p.leaf _ l 1
  · rw [Semiring.add_zero,o₁,show u b+α*v b+β*1-(u b+α*v b)=β by grind]
    exact q.leaf _ l _

theorem solution (p : EndData d w₁ X₁) (q : EndData e w₂ X₂)
    (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (h : Path b c (kernel hc σ) (kernel hc (regSuffix σ hb unit)) C S A' B')
    (z : Matches b c C S B' P T V W) (hr : 0 ≤ r) :
    Mean w₀ w₁ w₂ b c d e r (val (profile P T V W X₁ X₂) r) := by
  by_cases u : r=0
  · subst r
    rw [z.regZero hc h]
    exact originMean hc σ p q hb hl unit
  exact positiveMean p q hc hb hl unit h z (by grind)

#print axioms only
#print axioms solution
end JunctionLink

end Prism

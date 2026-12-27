import TaylorOffset
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}

variable {u v : Nat → R} {A B : R → R}

/-- Evaluation at squared arguments avoids choosing a branch of the square root. -/
structure Expansion (u : Nat → R) (A : R → R) : Prop where
  entire : Entire u
  sum : ∀ z, 0<z → High.Sum (term u (z^2)) (A z)

theorem Expansion.add (hc : CompleteUnit R) (h : Expansion u A) (g : Expansion v B) :
    Expansion (fun i => u i+v i) (fun z => A z+B z) := by
  have p : Entire (fun i => u i+v i) := by
    refine ⟨by intro i; have := h.entire.nn i; have := g.entire.nn i; grind,?_⟩
    intro r hr
    obtain ⟨a,q⟩ := h.entire.bound r hr
    obtain ⟨b,l⟩ := g.entire.bound r hr
    refine ⟨a+b,?_⟩
    intro n
    have eq : partialSum (term (fun i => u i+v i) r) n =
        partialSum (term u r) n+partialSum (term v r) n := by
      induction n with
      | zero => simp only [partialSum]; grind
      | succ n ih => simp only [partialSum,ih]; unfold term; grind
    have := q n; have := l n; grind
  refine ⟨p,?_⟩
  intro z hz
  have j := sq_nonneg (a:=z)
  obtain ⟨m,w⟩ := p.value hc j
  have a := h.sum z hz
  have b := g.sum z hz
  have t := High.transferSum (a:=1) (b:=1) (c:=-1)
    (h.entire.pos j) (g.entire.pos j) (p.pos j) a b w (by intro i; unfold term; grind)
  have s := High.transferSum (a:=-1) (b:=-1) (c:=1)
    (h.entire.pos j) (g.entire.pos j) (p.pos j) a b w (by intro i; unfold term; grind)
  rw [show A z+B z=m by grind]
  exact w

theorem Expansion.eq (p : Expansion u A) (q : Represents u B) (hz : 0<z) :
    B (z^2)=A z := by
  have v := q _ (sq_nonneg (a:=z))
  have t := p.sum z hz
  exact le_antisymm (v.2 _ t.1) (t.2 _ v.1)

theorem Expansion.shifted (hc : CompleteUnit R) (p : Expansion u A) :
    ∃ G, Represents (shift u) G ∧ ∀ z, 0<z → A z=u 0+z^2*G (z^2) := by
  obtain ⟨G,g⟩ := p.entire.offset.represent hc
  obtain ⟨H,h⟩ := p.entire.represent hc
  refine ⟨G,g,?_⟩
  intro z hz
  rw [←p.eq h hz]
  exact transferOffset p.entire h g sq_nonneg

end Clear


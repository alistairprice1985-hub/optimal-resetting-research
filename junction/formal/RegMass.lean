import ArborCompact
import RegBasis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Pr.crossing (p : Pr L F f) (hc : CompleteUnit R) (hl : 0 ≤ L)
    (a : F 0 ≤ y) (b : y ≤ F L) : ∃ t, Inside L t ∧ F t=y := by
  by_cases e : L=0
  · subst L
    exact ⟨0,⟨le_refl _,le_refl _⟩,by grind⟩
  let S := fun t => Inside L t ∧ F t ≤ y
  have i : S 0 := ⟨⟨le_refl _,hl⟩,a⟩
  obtain ⟨x,u,j⟩ := High.boundedLub hc S i (by grind : 0 < L) (fun _ h => h.1)
  have g : Inside L x := ⟨u _ i,j L (fun _ h => h.1.2)⟩
  refine ⟨x,g,?_⟩
  obtain ⟨l,r⟩ := g
  by_cases h : y < F x
  · obtain ⟨δ,k,z⟩ := Arbor.localLow p hc ⟨l,r⟩ h
    have := j (x-δ) (by
      intro t v
      have m := u t v
      by_cases n : x-δ<t
      · have := z t v.1 n (by grind)
        have := v.2; grind
      grind)
    grind
  by_cases q : F x < y
  · have t : 0 < L-x := by grind
    obtain ⟨δ,k,z⟩ := Arbor.localHigh p hc ⟨l,r⟩ q
    obtain ⟨a,d,o,g⟩ := smaller t k
    have b : Inside L (x+a) := ⟨by grind,by grind⟩
    have := u (x+a) ⟨b,le_of_lt (z _ b (by grind) (by grind))⟩
    grind
  grind

namespace Segment
variable (p : Segment w L K)
include p

theorem run (hx : Inside L x) (hy : Inside L y) (m : x ≤ y) :
    y-x ≤ I w y-I w x ∧ I w y-I w x ≤ (y-x)*K := by
  have q := (Pr.primitive p.speed.variation p.complete).increment p.complete hx.1 m hy.2
    (fun t i j => ⟨p.speed.floor t ⟨le_trans hx.1 i,le_trans j hy.2⟩,
      p.upper t ⟨le_trans hx.1 i,le_trans j hy.2⟩⟩)
  grind

theorem span (hx : Inside L x) : Inside p.mass (I w x) := by
  have a := p.run ⟨le_refl _,le_of_lt p.len⟩ hx hx.1
  have b := p.run hx (endpoint (le_of_lt p.len)) hx.2
  have z := p.speed.variation.zero p.complete (le_of_lt p.len)
  obtain ⟨_,_⟩ := hx
  unfold mass
  exact ⟨by grind,by grind⟩

theorem preimage (hy : Inside p.mass y) : ∃ t, Inside L t ∧ I w t=y := by
  apply (Pr.primitive p.speed.variation p.complete).crossing p.complete (le_of_lt p.len) _ hy.2
  rw [p.speed.variation.zero p.complete (le_of_lt p.len)]
  exact hy.1

open Classical in
noncomputable def space (y : R) :=
  if h : Inside p.mass y then Classical.choose (p.preimage h) else 0

theorem spec (hy : Inside p.mass y) : Inside L (p.space y) ∧ I w (p.space y)=y := by
  unfold space
  rw [dif_pos hy]
  exact Classical.choose_spec (p.preimage hy)

theorem ordered (hx : Inside L x) (hy : Inside L y) (h : I w x ≤ I w y) : x ≤ y := by
  by_cases m : y ≤ x
  · have := p.run hy hx m; grind
  grind

theorem right (hx : Inside L x) : p.space (I w x)=x := by
  obtain ⟨i,l⟩ := p.spec (p.span hx)
  exact le_antisymm (p.ordered i hx (by grind)) (p.ordered hx i (by grind))

theorem first : p.space 0=0 := by
  have h := p.right (x:=0) ⟨le_refl _,le_of_lt p.len⟩
  rwa [p.speed.variation.zero p.complete (le_of_lt p.len)] at h

theorem last : p.space p.mass=L := p.right (endpoint (le_of_lt p.len))
theorem inc (hx : Inside p.mass x) (hy : Inside p.mass y) (h : x ≤ y) :
    p.space x ≤ p.space y := p.ordered (p.spec hx).1 (p.spec hy).1 (by
      rw [(p.spec hx).2,(p.spec hy).2]; exact h)

#print axioms inc
end Segment

end Short.RI

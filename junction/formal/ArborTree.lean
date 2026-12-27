import ArborSlope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

def End (a b : R) := a<0 → 0≤b

theorem Edge.start (h : Edge L F f) (hc : CompleteUnit R) (q : End (F L) (f L)) :
    End (F 0) (f 0) ∧ (0≤F 0 → Nonneg L F) := by
  obtain ⟨x,i,t⟩ := attain h.position hc h.length
  have l := h.length
  have u := t 0 ⟨le_refl _,l⟩
  by_cases k : F x<0
  · have m : MinAt L F x := ⟨i,k,t⟩
    have z : x=0 := by
      by_cases b : 0<x
      · have v := h.left hc m b
        by_cases e : x=L
        · subst L
          have := q k
          grind
        have := h.right hc m (show x<L by have := i.2; grind)
        grind
      have := i.1
      grind
    subst x
    refine ⟨fun _ => ?_,fun _ => by grind⟩
    by_cases e : L=0
    · subst L
      exact q k
    exact le_of_lt (h.right hc m (by grind))
  exact ⟨fun _ => by grind,fun _ y j => by have := t y j; grind⟩

/-- Orientation target to junction, junction to reset, reset to
    first leaf, junction to second leaf. A zero length is permitted. -/
structure Tree (R : Type) where
  trunk : R → R
  bridge : R → R
  back : R → R
  side : R → R

structure Joined (c b : R) (U V : Tree R) : Prop where
  fork : U.trunk c=U.bridge 0 ∧ U.trunk c=U.side 0
  joint : U.bridge b=U.back 0
  forkFlux : V.trunk c=V.bridge 0+V.side 0
  jointFlux : V.bridge b=V.back 0

def Ends (c b d e : R) (U V : Tree R) :=
  Joined c b U V ∧ 0≤U.trunk 0 ∧ End (U.back d) (V.back d) ∧ End (U.side e) (V.side e)

def Each (c b d e : R) (U : Tree R) :=
  Nonneg c U.trunk ∧ Nonneg b U.bridge ∧ Nonneg d U.back ∧ Nonneg e U.side

variable {U V : Tree R}

theorem tree (hc : CompleteUnit R) (h : Ends c b d e U V)
    (t : Edge c U.trunk V.trunk) (r : Edge b U.bridge V.bridge)
    (a : Edge d U.back V.back) (s : Edge e U.side V.side) :
    Each c b d e U := by
  obtain ⟨⟨⟨j,k⟩,l,m,n⟩,x,y,z⟩ := h
  obtain ⟨f,g⟩ := a.start hc y
  obtain ⟨p,q⟩ := s.start hc z
  obtain ⟨v,w⟩ := r.start hc (by rw [l,n]; exact f)
  have u : End (U.trunk c) (V.trunk c) := by
    intro i
    have := v (by grind)
    have := p (by grind)
    grind
  have h1 := (t.start hc u).2 x
  have h2 := h1 c ⟨t.length,le_refl _⟩
  have h3 := w (by grind)
  have h4 := h3 b ⟨r.length,le_refl _⟩
  exact ⟨h1,h3,g (by grind),q (by grind)⟩

#print axioms tree

end Arbor

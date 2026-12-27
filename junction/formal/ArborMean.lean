import ArborOrient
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

variable {w₀ u₁ u₂ : R → R} {m : Nat → R → R}
variable {C₀ B₀ D₀ E₀ : Matrix R} {W : Arbor.Tree R}

theorem Network.four (p : Network c b d e W) (hc : CompleteUnit R) (hs : 0<s) :
    ∃ C B D E, Four c b d e s W C B D E := by
  obtain ⟨c0,b0,d0,e0⟩ := p.lengths
  obtain ⟨C,t⟩ := basis hc c0 p.trunk hs
  obtain ⟨B,r⟩ := basis hc b0 p.bridge hs
  obtain ⟨D,y⟩ := basis hc d0 p.back hs
  obtain ⟨E,z⟩ := basis hc e0 p.side hs
  exact ⟨C,B,D,E,t,r,y,z⟩

theorem Four.value (p : Four c b d e s (oriented b c w₀ u₁ u₂) C₀ B₀ D₀ E₀)
    (hc : CompleteUnit R) (h : Mean w₀ u₁ u₂ b c d e s x) :
    1+s*x=factor C₀ B₀ D₀ E₀ := by
  have t := Short.RI.Tree.map (s:=1) (q:=s) (e:=0) h (by grind)
  obtain ⟨F,f,H,g,u,v,i,j,k,l,y⟩ := t
  obtain ⟨u1,u2⟩ := p.bridge.reverse u
  have v1 := (p.trunk.reverse v).1
  have m1 := p.back.leaf hc l
  have m2 := p.side.leaf hc y
  have d0 : F 0=1 := by grind
  have d1 : f 0=load D₀ := by grind
  have d2 : g 0=f b+load E₀*F b := by grind
  rw [←k,v1,j,d2,u1,u2,d0,d1]
  unfold factor
  grind

theorem fromMean (p : Network c b d e (oriented b c w₀ u₁ u₂)) (hc : CompleteUnit R)
    (h : ∀ s, 0<s → Mean w₀ u₁ u₂ b c d e s (m 0 s)) :
    Physical c b d e (oriented b c w₀ u₁ u₂) m := by
  intro t i
  obtain ⟨C,B,D,E,v⟩ := p.four hc i
  exact ⟨C,B,D,E,v,v.value hc (h t i)⟩

#print axioms fromMean

end Arbor

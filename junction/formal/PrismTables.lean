import PrismLimb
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

open Bridge Witness Moments
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

def sideFactor (K c : R) (T₁ T₂ : R → High.Block R) (U : R → Jet R) (t : R) :=
  ((T₁ (K⁻¹*t)).C.v+t*(T₁ (K⁻¹*t)).S.v*(K⁻¹*(U (K⁻¹*t)).v))*
    (c⁻¹*(T₂ (K⁻¹*t)).S.v)

def middle (K : R) (T : R → High.Block R) (P U : R → Jet R) (t : R) :=
  K⁻¹*((P (K⁻¹*t)).v+(T (K⁻¹*t)).S.v*(U (K⁻¹*t)).v)

structure Ladders (K : R) (S₀ M₀ U₀ Y₀ : Table R) : Prop where
  path : ∀ n,Ladder S₀ n
  center : ∀ n,Ladder M₀ n
  turn : ∀ n,Ladder U₀ n
  arm : ∀ n,Ladder Y₀ n

structure Tables (K c : R) (T T₁ T₂ : R → High.Block R) (P U V : R → Jet R)
    (S₀ M₀ U₀ Y₀ : Table R) : Prop extends Ladders K S₀ M₀ U₀ Y₀ where
  path0 : ∀ t,0<t → S₀ 0 t=(T t).S.v
  center0 : ∀ t,0<t → M₀ 0 t=middle K T P U t
  turn0 : ∀ t,0<t → U₀ 0 t=sideFactor K c T₁ T₂ U t
  arm0 : ∀ t,0<t → Y₀ 0 t=K⁻¹*(V (K⁻¹*t)).v

theorem Frame.tower (hc : CompleteUnit R) (p : Frame L ρ T φ) :
    Tower (fun t => (T t).C.v) ∧ Tower (fun t => (T t).S.v) := by
  obtain ⟨_,_,q⟩ := regPair hc p.length p.density
  exact ⟨Tower.series hc (q.cos.entire (endpoint p.length)) (p.cos hc p.density).val,
    Tower.series hc (q.sin.entire (endpoint p.length)) (p.sin hc p.density).val⟩

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Physical.tables [Euclidean R] (hc : CompleteUnit R) (hk : 1≤K) (hl : 0<e)
    (hs : 0<s) : ∃ S₀ M₀ U₀ Y₀, Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀ ∧
      SideValue e K w₂ Y₀ ∧ ArmAt Y₀ s := by
  obtain ⟨_,_,q⟩ := regPair hc p₀.path.length p₀.path.density
  have o := Tower.series hc (q.cos.entire (endpoint p₀.path.length)).offset
    (p₀.offset hc p₀.path.density).val
  have f := p₀.behind.tower hc
  have g := (p₀.path.tower hc).2
  obtain ⟨a,b⟩ := p₀.first.tower hc
  have v := (p₀.second.tower hc).2
  obtain ⟨Y₀,l,u,t,w⟩ := p₀.other.side hc hl hk hs
  obtain ⟨M₀,m,j⟩ := (Tower.const K⁻¹).mul ((o.add (g.mul f)).arg hk)
  obtain ⟨U₀,h,i⟩ := ((a.arg hk).add ((Tower.variableR.mul (b.arg hk)).mul
    ((Tower.const K⁻¹).mul (f.arg hk)))).mul ((Tower.const c⁻¹).mul (v.arg hk))
  obtain ⟨S₀,x,y⟩ := g
  exact ⟨_,_,_,_,⟨⟨y,j,i,l⟩,x,m,h,u⟩,t,w⟩

#print axioms Physical.tables

end Prism

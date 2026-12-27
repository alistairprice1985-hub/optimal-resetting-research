import SemigroupUniqueGraph

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

/-- One reset rate. T is killed, absorb T acts on the whole compact graph
    including its absorbing target. U is the graph of mean absorption times. -/
structure Dynamics (c b d e r:R) (W:Arbor.Tree R) (T:R → Arbor.Tree R → Arbor.Tree R)
    (U:Arbor.Tree R) : Prop where
  killed : Killed c b d e r W T
  feller : Feller c b d e r W (absorb T)
  unique : ∀ A,Feller c b d e r W A → ∀ t,0≤t → ∀ V,CGraph c b d e V →
    Same c b d e (absorb T t V) (A t V)
  spatial : Potential c b d e r W U (unit R)
  regular : C₀ c b d e U
  total : ∀ o:Spot c b d e,∀ x,Lifetime (life T o) x ↔ x=o.get U
  positive : ∀ o:Spot c b d e,0<o.get U ↔ o.active
  survival : ∀ o:Spot c b d e,Decay (life T o) ∧ ∀ L,EdgeC L (life T o)
  geometric : ∀ B,Size c b d e B U → 0<B → ∀ o:Spot c b d e,∀ n:Nat,∀ t:R,
      (n:R)*(2*B)≤t → (2:R)^n*life T o t≤1
  mass : ∀ o:Spot c b d e,∀ t:R,0≤t → ∀ z:R,life T o t≤z ↔
    ∀ V,C₀ c b d e V → Each c b d e V → BelowG c b d e V (unit R) → o.get (absorb T t V)≤z
  inverse : ∀ V,CGraph c b d e V → ∃ H,Potential c b d e r W H V ∧ C₀ c b d e H ∧
    (∀ J,Potential c b d e r W J V → Same c b d e H J) ∧
    (∀ o:Spot c b d e,∀ x,Improper (point T o V) x ↔ x=o.get H) ∧
    (Each c b d e V → ∀ o:Spot c b d e,∀ x,Lifetime (point T o V) x ↔ x=o.get H)

theorem Killed.dynamics (p:Killed c b d e r W S₁) (hc:CompleteUnit R)
    (nw:Network c b d e W) (rr:0≤r) (cp:0<c) (q:Potential c b d e r W U (unit R)) :
    Dynamics c b d e r W S₁ U := by
  have f:=p.feller hc nw rr cp
  refine ⟨p,f,fun _ g _ j _ v=>f.unique g hc nw rr q j v,q,q.continuous hc nw,?_,
    p.positiveMean hc nw rr cp q,
    fun o=>⟨p.lifeDecay hc nw rr cp o,p.lifeContinuous hc cp o⟩,
    fun _ k i o n _ j=>p.lifeGeometric hc nw rr cp q k i o n j,
    fun o _ j=>p.lifeSup hc cp o j,fun _ v=>p.inverse hc nw rr cp q v⟩
  intro o x
  have g:=p.lifeMean hc nw rr cp q o
  exact ⟨fun h=>h.unique g,fun y=>by rw [y];exact g⟩

open Short.RI.Occ Prism.JunctionLink
variable {w₀ w₁ w₂:R → R}

theorem rateDynamics (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K) (rr:0≤r) :
    ∃ T U Q,Dynamics c b d e r (oriented b c w₀ w₁ w₂) T U ∧
      PositiveLaw w₀ w₁ w₂ b c d e r Q ∧
      (∀ t X,admissible b c d e X → Q t X=(T t (readObs b c X)).back 0) ∧
      U.back 0=physicalMean g hc r ∧ (∀ x,Total T x ↔ x=physicalMean g hc r) := by
  obtain ⟨i,j,k⟩:=g.floor
  obtain ⟨a,l,t,m,n⟩:=g.lengths
  have w:=graph i a l t j k m n
  obtain ⟨T,Q,p,h,v,z⟩:=mediumDynamics hc g rr
  obtain ⟨U,q,y⟩:=mediumPotential hc g rr
  exact ⟨T,U,Q,p.dynamics hc w rr l q,h,v,y,(z T p).2.2⟩

/-- A family of actual Feller semigroups realizing the optimization result. -/
theorem semigroupFamily (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K) :
    Result g hc (physicalMean g hc) ∧
    ∃ (T:R → R → Arbor.Tree R → Arbor.Tree R) (U:R → Arbor.Tree R)
      (Q:R → R → Obs R → R),∀ r,0≤r →
      Dynamics c b d e r (oriented b c w₀ w₁ w₂) (T r) (U r) ∧
      PositiveLaw w₀ w₁ w₂ b c d e r (Q r) ∧
      (∀ t X,admissible b c d e X → Q r t X=(T r t (readObs b c X)).back 0) ∧
      (U r).back 0=physicalMean g hc r ∧ (∀ x,Total (T r) x ↔ x=physicalMean g hc r) := by
  classical
  have y (r:R) : ∃ T U Q,0≤r →
      Dynamics c b d e r (oriented b c w₀ w₁ w₂) T U ∧
      PositiveLaw w₀ w₁ w₂ b c d e r Q ∧
      (∀ t X,admissible b c d e X → Q t X=(T t (readObs b c X)).back 0) ∧
      U.back 0=physicalMean g hc r ∧ (∀ x,Total T x ↔ x=physicalMean g hc r) := by
    by_cases i:0≤r
    · obtain ⟨T,U,Q,z⟩:=rateDynamics hc g i
      exact ⟨T,U,Q,fun _=>z⟩
    exact ⟨fun _ V=>V,unit R,fun _ _=>0,fun z=>False.elim (i z)⟩
  let z r:=Classical.choose_spec (y r)
  let k r:=Classical.choose_spec (z r)
  exact ⟨canonical hc g,fun r=>Classical.choose (y r),fun r=>Classical.choose (z r),
    fun r=>Classical.choose (k r),fun r=>Classical.choose_spec (k r)⟩

#print axioms Killed.dynamics
#print axioms rateDynamics
#print axioms semigroupFamily

end Stopped


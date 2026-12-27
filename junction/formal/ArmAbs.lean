import ArmAbsBare
/-!
# Sharp count for homogeneous arms on a regulated path

The signed optical difference p is allowed to be negative. The transfer
calculation Radiant.data supplies a coefficient identity. ArmAbsRec proves
that the normalized numerator sequence a satisfies
  (E-p²)²(E-q²)² a > 0
with E the forward shift. This permits a discrete proof in place of
differentiating the numerator eight times on the real axis. ArmAbsSign
rules out even a weak +,-,+,- pattern in the coefficient increments.
ArmAbsExtract transports a confluent derivative zero list to such a
pattern, by interlacing ordered samples in the derivative chain.

The conclusion on the closed half-axis uses ordinary successive
derivatives and counts all repeated entries, including those at zero.
The positive-axis bound uses the native normalized table of the medium.
-/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open Short.Vol Short.RI YLow Prism.JunctionLink
variable {w₀ w₁ w₂ : R → R} {hc:CompleteUnit R}

structure Conclusion (g₀ : Arbor.Medium w₀ w₁ w₂ b c x y K) (hc:CompleteUnit R) (f:R → R) : Prop where
  closed : Closed f 3
  one : x=0 ∨ y=0 → Closed f 1
  positive : ∀ {n:Nat} {t:R} {F:Nat → R},Roots (Stationary (g₀.meanTable hc)) n t F →
    n≤3 ∧ (x=0 ∨ y=0 → n≤1)
  wells : ∀ {l:List R}, l.Nodup → (∀ r,r∈l → Well f r) → l.length≤2 ∧ (x=0 ∨ y=0 → l.length≤1)

theorem homogeneous (hc:CompleteUnit R) (g₀ : Arbor.Medium w₀ w₁ w₂ b c x y K)
    (h₁ : ∀ t,Inside x t → w₁ t=w₁ 0) (h₂ : ∀ t,Inside y t → w₂ t=w₂ 0)
    (e:Result g₀ hc f) : Conclusion g₀ hc f := by
  obtain ⟨_,_,_,l,u⟩ := g₀.lengths
  have a : Closed f 3 ∧ (x=0 ∨ y=0 → Closed f 1) := by
    by_cases p:0<x+y
    · obtain ⟨d,v⟩ := Radiant.data hc g₀ h₁ h₂ p
      obtain ⟨T,j,k⟩ := e.smooth
      obtain ⟨s,r⟩ := d.closed hc (g₀.solved hc).2 j.diff
        (fun t h=>(k t (le_of_lt h)).symm.trans (e.positive t h))
      have same (n:Nat) (o:Closed (val T) n) : Closed f n := by
        obtain ⟨m,c,b,w⟩ := o
        exact ⟨m,c,fun t h=>(b t h).trans (k t h).symm,w⟩
      exact ⟨same _ s,fun h=>same _ (r (v h))⟩
    have : x=0 := by grind
    have : y=0 := by grind
    subst x;subst y
    exact ⟨bare hc g₀ e 3,fun _=>bare hc g₀ e 1⟩
  have z {n:Nat} {t:R} {F:Nat → R} (r:Roots (Stationary (g₀.meanTable hc)) n t F) :
      n≤3 ∧ (x=0 ∨ y=0 → n≤1) := by
    by_cases p:0<x+y
    · obtain ⟨d,v⟩ := Radiant.data hc g₀ h₁ h₂ p
      exact ⟨d.count (k:=0) hc (g₀.solved hc).2 r (by intros;omega),
        fun j=>d.single (k:=0) hc (g₀.solved hc).2 r (v j) (by intros;omega)⟩
    have : x=0 := by grind
    have : y=0 := by grind
    subst x;subst y
    by_cases b:0<n
    · have w : g₀.meanTable hc 1 (F 0)=0 := r.zero (i:=0) b
      have := Radiant.increasing hc g₀ (r.range 0 b).1;grind
    exact ⟨by omega,fun _=>by omega⟩
  refine ⟨a.1,a.2,fun r=>z r,?_⟩
  intro l h w
  obtain ⟨V,o⟩ := Prism.JunctionLink.physical hc g₀
  have eq (r:R) (p:0≤r) : f r=val V r := (o.spatial r p _).mp ((e.spatial r p _).mpr rfl)
  have v (r:R) (i:r∈l) : Well (val V) r := by
    obtain ⟨p,δ,k,u⟩ := w r i
    exact ⟨p,δ,k,fun s j a b=>by rw [←eq r p,←eq s j];exact u s j a b⟩
  obtain ⟨t,τ,r⟩ := o.wellRoots h v
  obtain ⟨a,b⟩ := z r
  unfold required at a b
  constructor
  · split at a <;> omega
  intro i
  specialize b i
  split at b <;> omega

theorem physical (hc:CompleteUnit R) (g₀ : Arbor.Medium w₀ w₁ w₂ b c x y K)
    (h₁ : ∀ t,Inside x t → w₁ t=w₁ 0) (h₂ : ∀ t,Inside y t → w₂ t=w₂ 0) :
    Conclusion g₀ hc (physicalMean g₀ hc) := homogeneous hc g₀ h₁ h₂ (canonical hc g₀)

#print axioms homogeneous
#print axioms physical
end ArmAbs

import SemigroupDomain
import StoppedPositive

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

open Short.RI.Occ
variable {w₀ w₁ w₂:R → R}

/-- The operators are represented by functions on edge parameter spaces.
    Equality, norms and limits are taken on the physical graph only. -/
structure Semigroup (c b d e r:R) (W:Arbor.Tree R) (T:R → Arbor.Tree R → Arbor.Tree R) : Prop where
  preserves : ∀ t,0≤t → ∀ U,C₀ c b d e U → C₀ c b d e (T t U)
  identity : ∀ U,C₀ c b d e U → Same c b d e (T 0 U) U
  compose : ∀ s t,0≤s → 0≤t → ∀ U,C₀ c b d e U → Same c b d e (T (s+t) U) (T t (T s U))
  linear : ∀ t,0≤t → ∀ U V, RegTree c b d e U → RegTree c b d e V →
    ∀ a,Same c b d e (T t (mix a U V)) (mix a (T t U) (T t V))
  positive : ∀ t,0≤t → ∀ U, RegTree c b d e U → Each c b d e U → Each c b d e (T t U)
  contract : ∀ t,0≤t → ∀ U V,RegTree c b d e U → RegTree c b d e V →
    ∀ ε,0≤ε → Close c b d e ε U V → Close c b d e ε (T t U) (T t V)
  bounded : ∀ t,0≤t → ∀ U,RegTree c b d e U →
    ∀ B,0≤B → Size c b d e B U → Size c b d e B (T t U)
  continuous : ∀ U,C₀ c b d e U → ∀ M ε:R,0≤M → 0<ε →
    ∃ δ:R,0<δ ∧ ∀ s t:R, 0≤s → s≤t → t≤M → t≤s+δ → Close c b d e ε (T s U) (T t U)
  generator : ∀ U V,C₀ c b d e U → C₀ c b d e V →
    ((∀ ε:R,0<ε → thin (fun t => Close c b d e (t*ε) (T t U) (mix t U V))) ↔
    Acts c b d e r W U V)

theorem Frame.semigroup (D₀ : Frame c b d e r W) (N:Ultra R) :
    Semigroup c b d e r W (D₀.flow N) := by
  have hc := D₀.comp
  have a := D₀.net.lengths
  refine ⟨fun _ t _ p => ((p.strong hc a).invariant D₀ N t).c₀ hc a,
    fun _ p => (p.strong hc a).identity D₀ N,
    fun _ _ i j _ p => (p.strong hc a).compose D₀ N i j,
    fun t _ _ _ p q z => D₀.linear N t z p q,
    fun t _ _ p q => D₀.flowPositive N t p q,
    fun t _ _ _ p q _ k y => D₀.contract N t p q k y,?_,?_,
    fun _ _ p q => D₀.domain N p q⟩
  · intro t i U u B l k
    apply ofSpot
    intro z
    have s := D₀.flowLim N t u z
    have f := D₀.event N (p:=fun h => -B≤z.get (D₀.seq U h (tick h t)) ∧
      z.get (D₀.seq U h (tick h t))≤B) (fun h v =>
        ((D₀.walk U u h v).bounded v l (by rw [D₀.start];exact k) _).atSpot z)
    exact ⟨(Lim.const N _).le s (expand f (fun _ j => j.1)),s.le (Lim.const N _) (expand f (fun _ j => j.2))⟩
  intro U p M ε l k
  obtain ⟨δ,j,w⟩ := (p.strong hc a).continuous D₀ l k
  exact ⟨δ,j,w N⟩

theorem strongLaw (hc : CompleteUnit R)
    (q : Network c b d e (oriented b c w₀ w₁ w₂)) (i : 0≤r) :
    ∃ T M, Semigroup c b d e r (oriented b c w₀ w₁ w₂) T ∧
      PositiveLaw w₀ w₁ w₂ b c d e r M ∧
      ∀ t X,admissible b c d e X → M t X=(T t (readObs b c X)).back 0 := by
  obtain ⟨D₁⟩ := frame hc q i
  obtain ⟨N₁⟩ := free (R:=R)
  exact ⟨_,_,D₁.semigroup N₁,positive D₁ N₁,fun t _ p => D₁.agree N₁ t p⟩

#print axioms strongLaw
end Stopped

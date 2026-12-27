import HorizonEstimate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

/-- We count zeros of the level equation itself, including only distinct contacts.
    This avoids a sign hypothesis on the derivative next to a barrier. -/
structure Contacts (F:Table R) (M δ:R) (n:Nat) (τ:Nat→R) : Prop where
  range : ∀ i,i<n → 0<τ i ∧ τ i≤δ
  strict : ∀ i j,i<j → j<n → τ i<τ j
  level : ∀ i,i<n → F 0 (τ i)=M

def shifted (H:Table R) (β:Nat→R) (δ M:R) (m:Nat) (i:Nat) (x:R) :=
  Tower.ordinary H i x-M*Tower.jet β δ m i x

theorem shiftedLinks (h:Ladder H k) : Tower.Links (shifted H β δ M m) k:=by
  intro i l
  have d := (Tower.valid h i l).sub
    ((Moments.Der.const M).mul (Tower.jetValid (b:=β) (δ:=δ) (d:=m) k i l))
  refine ⟨⟨_,_,_,_,Moments.Der.const 1,d,fun _ _=>zero_lt_one,
    fun _ _=>le_refl _,?_,?_⟩⟩
  · intro y _; unfold shifted;grind
  intro y _; unfold shifted;grind

theorem shiftRoots (h:Contacts F M δ n τ)
    (e:∀x,H 0 x=Tower.product β δ m x*F 0 x) :
    Roots (shifted H β δ M m) n δ τ := by
  refine ⟨h.range,?_,?_⟩
  · intro i j a b
    by_cases q:i=j
    · rw [q];exact le_refl _
    exact le_of_lt (h.strict i j (by omega) b)
  intro i j l u v
  have r:i=j:=by
    by_cases a:i=j
    · exact a
    have b:=h.strict i j (by omega) u;grind
  subst j
  rw [Nat.sub_self,shifted,Tower.ordinary,Tower.signFac,Tower.base,e,h.level i u]
  grind
#print axioms shiftedLinks
#print axioms shiftRoots

end Prism.Precision

import PreciseContacts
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

theorem collapse (h:0<δ) (p:∀i,i<m → 0<β i) : Tower.product β δ m δ=1 := by
  induction m with
  | zero => rw [Tower.product]
  | succ m ih =>
    rw [Tower.product,ih (fun i hi=>p i (by omega)),
      show δ+β m=β m+δ by grind,Field.mul_inv_cancel (by have := p m (by omega);grind)]
    grind

theorem spread (hc:CompleteUnit R) (hp:0<δ) (p:∀i,i<m → 0<β i)
    (r:Contacts F M δ (k+1) τ) (h:Ladder H k)
    (e:∀x,H 0 x=Tower.product β δ m x*F 0 x) (u:m<k) :
    ∃x,0<x ∧ x≤δ ∧ H k x=0 ∧
      ∀B:R,0≤B → (∀ y,x≤y → y≤δ → Abs (H k y) B) → F 0 δ-M≤B*δ^k := by
  obtain ⟨x,a,b,v,j⟩:=Tower.sweep hc (shiftedLinks h) (shiftRoots r e)
  have s:=Tower.regular hp p
  have z (y:R):shifted H β δ M m k y=Tower.signFac k*H k y:=by
    rw [shifted,Tower.ordinary,s.stop _ u];grind
  rw [z] at v
  have g:H k x=0:=by
    apply Tower.inject (Tower.pos k)
    rcases Tower.signs (R:=R) k with l|l <;>rw [l] at v <;>grind
  refine ⟨x,a,b,g,?_⟩
  intro B nb q
  have d:=j δ (Tower.fac k*B) (le_refl _) (mul_nonneg (le_of_lt (Tower.pos k)) nb)
    (fun t l r => by rw [z];exact Tower.signedBox k (q t l r))
  have l:=d.2
  rw [shifted,Tower.ordinary,Tower.signFac,e,Tower.base,collapse hp p] at l
  apply Tower.cancel (Tower.pos k)
  grind
#print axioms spread

end Prism.Precision

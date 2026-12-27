import PreciseSpread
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

theorem margin (hp:0<δ) (ok:0≤B) (h:x≤2*(B*((18*δ)⁻¹)^k)*δ^k) :
    2^k*x≤2*B:=by
  have a:=inv_pos_iff.mpr (show 0<18*δ by grind)
  have i:=mul_le_mul_of_nonneg_right (show 2*δ≤18*δ by grind) (le_of_lt a)
  rw [Field.mul_inv_cancel (by grind)] at i
  have y:=powWeak (mul_nonneg (show 0≤2*δ by grind) (le_of_lt a)) i k
  rw [Moments.pow_mul_base,Moments.pow_mul_base,Semiring.one_pow] at y
  have j:=mul_le_mul_of_nonneg_left y (show 0≤2*B by grind)
  have z:=mul_le_mul_of_nonneg_left h (High.pow_nn (show (0:R)≤2 by grind) k)
  grind

variable [Euclidean R]

/-- If the pole-free part costs B and k exceeds the clearing degree,
    k+1 contacts force a small level deviation at the right endpoint. -/
theorem estimate (a:Sheet F δ B m) (hc:CompleteUnit R) (hp:0<δ)
    (h:Ladder F (k+1)) (ok:0≤B) (dk:m<k) (r:Contacts F M δ (k+1) τ) :
    2^k*(F 0 δ-M) ≤ 2*B := by
  obtain ⟨β,μ,ω,n,g,b,p,l,j,y,v⟩ := a.clear
  obtain ⟨H,hh,eq⟩ := polynomial β δ m h
  have c := Witness.diffLadder hh (Backdrop.chunkLadder (ω:=ω) p n (k+1))
  have rem (x:R) (hx:0<x) (w:x≤δ) : Abs (H k x-chunk μ ω n k x) (B*((18*δ)⁻¹)^k) := by
    apply Witness.cauchyBox (m:=fun i x=>H i x-chunk μ ω n i x) hc hp c _ j y hx (by grind)
    intro t u e
    dsimp only
    rw [eq,v t u e]
    grind
  obtain ⟨x,u,w,z,q⟩:=spread hc hp b r (fun i hi=>hh i (by omega)) eq dk
  have f : Abs (chunk μ ω n k x) (B*((18*δ)⁻¹)^k):=by
    have := rem x u w
    unfold Abs at *;grind
  apply margin hp ok
  apply q _ (by have := f.nn;grind)
  intro t a h
  have i:=chunkMono p l u a f
  have := (rem t (by grind) h).add i
  unfold Abs at *;grind
#print axioms estimate

end Prism.Precision

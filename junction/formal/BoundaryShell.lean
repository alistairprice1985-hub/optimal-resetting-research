import BoundaryDesign
import BoundaryPhysical
import BoundaryJets
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

/-- Both the physical profile and the mounted solver use physical length X.
    Only the auxiliary family uses X/b as its length. -/
structure Shell (G : Join.Grid E₀ n z d s L ε) (D X B K b : R) (mode : Design R) where
  base : Join.Family G D (b⁻¹*X) B (1024*B)
  radius : R
  bound : Envelope L X K radius ε
  small : radius≤1
  dp : 1≤D
  bp : 1≤B
  left : 0<b
  right : b≤1
  raw : ∀ p, Deck (2*n) (64*z) p → Segment (physical b⁻¹ (profile B (base.js p))) X K
  speed : (Nat → R) → R → R
  vary : Bern.UniformOn (2*n) (Deck (2*n) (64*z)) X (fun p => I (speed p))
  seg : ∀ p,Deck (2*n) (64*z) p → Segment (speed p) X K
  solver : ∀ p,∀ q : Deck (2*n) (64*z) p, Solver (seg p q)
  member : ∀ p,Deck (2*n) (64*z) p → mode.accepts (speed p)
  close : ∀ p,Deck (2*n) (64*z) p →
    nearWeight X radius (physical b⁻¹ (profile B (base.js p))) (speed p)

theorem mount (G : Join.Grid E₀ n z d s L ε) (hc : CompleteUnit R) (l : 1≤L)
    (dl : 1≤D) (du : D≤2) (xl : E₀ (2*s)≤b⁻¹*X) (bl : 1≤B)
    (lo : 4≤B*(E₀ (-2*s))^2) (hi : (b⁻¹)^2*(1024*B)≤K)
    (i : 0<b) (j : b≤1) (mode : Design R) :
    Nonempty (Shell G D X B K b mode) := by
  classical
  obtain ⟨F,f⟩:=G.placeContinuous hc dl du xl bl lo (le_refl (1024*B))
  have u:=inv_pos_iff.mpr i
  have h : 1≤b⁻¹:=(mul_le_mul_iff_of_pos_left i).mp (by
    rw [Field.mul_inv_cancel (by grind)];grind)
  let W:=fun p=>physical b⁻¹ (profile B (F.js p))
  have a (p) (q : Deck (2*n) (64*z) p) : Segment (W p) X K :=
    physicalSegment (F.installed p q).arm h rfl hi
  have g:=a _ (Deck.null (by have :=G.zp;grind))
  obtain ⟨e,t,v⟩:=fitting g.bound G.ep l X
  obtain ⟨V,r,c⟩:=mode.approximate hc g.len g.bound t.ep a (fun _ l₀=>scaledFamily u rfl
    (fun p q =>(F.installed p q).arm) a f l₀)
  exact ⟨⟨F,e,t,v,dl,bl,i,j,a,V,r,fun p q=>(c p q).1,
    fun p q=>Classical.choice (solverExists (c p q).1),
    fun p q=>(c p q).2.1,fun p q=>(c p q).2.2⟩⟩

#print axioms mount

end Boundary
end Optical.Taper

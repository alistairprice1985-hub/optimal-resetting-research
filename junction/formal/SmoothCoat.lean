import SmoothContinuity
import ProfileMain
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
variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

structure Coat (G : Join.Grid E₀ n z d s L ε) (D X B K : R) where
  base : Join.Family G D X B K
  radius : R
  bound : Envelope L X K radius ε
  dp : 1≤D
  bp : 1≤B
  speed : (Nat → R) → R → R
  varying : Bern.UniformOn (2*n) (Deck (2*n) (64*z)) X (fun p => I (speed p))
  seg : ∀ p,Deck (2*n) (64*z) p → Segment (speed p) X K
  solver : ∀ p,∀ q : Deck (2*n) (64*z) p, Solver (seg p q)
  polynomial : ∀ p,Deck (2*n) (64*z) p → Bern.Polynomial (speed p)
  same : ∀ p,Deck (2*n) (64*z) p → I (speed p) X=I (profile B (base.js p)) X
  close : ∀ p,Deck (2*n) (64*z) p → nearWeight X radius (profile B (base.js p)) (speed p)

theorem coat (G : Join.Grid E₀ n z d s L ε) (hc : CompleteUnit R) (l : 1≤L)
    (dl : 1≤D) (du : D≤2) (xl : E₀ (2*s)≤X) (bl : 1≤B)
    (lo : 4≤B*(E₀ (-2*s))^2) (hi : 1024*B≤K) :
    Nonempty (Coat G D X B K) := by
  classical
  obtain ⟨F,f⟩:=G.placeContinuous hc dl du xl bl lo hi
  have k : 0<K:=by grind
  obtain ⟨e,j⟩:=envelope k G.ep l X
  obtain ⟨m,t⟩:=Bern.family hc (lt_of_lt_of_le (G.setup.exp.pos _) xl) k j.ep
  obtain ⟨_,w,r⟩:=t (W:=fun p => profile B (F.js p)) (fun p q => (F.installed p q).arm) f
  exact ⟨⟨F,e,j,dl,bl,_,w,fun p q => (r p q).1,
    fun p q => Classical.choice (solverExists (r p q).1),fun p q => (r p q).2.1,
    fun p q => (r p q).2.2.1,fun p q => (r p q).2.2.2⟩⟩
#print axioms coat

end Optical.Taper

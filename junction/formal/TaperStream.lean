import TaperSum
import TaylorOffset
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

open Short.Taylor
theorem splitSeries (hc : CompleteUnit R) (h : Book S δ n f A)
    (low : ∀ y,S y → 0≤f y) (s : 2*A≤1) (j : Entire p)
    (u : ∀ i,p i≤B) (v : Represents p F) :
    ∃ G, Book S δ n G (2*B) ∧ ∀ y,S y → F (f y)=p 0+f y*G y := by
  obtain ⟨X,x⟩:=j.offset.realize hc
  have bp:=le_trans (j.nn 0) (u 0)
  refine ⟨fun y => (X (f y)).v,?_,fun y w => transferOffset j v x.val (low y w)⟩
  exact h.series hc low j.offset.nn (fun y w => x.val _ (low y w))
    (geometric h.nn s bp (fun i => u (i+1)))

theorem splitTwice (hc : CompleteUnit R) (h : Book S δ n f A)
    (low : ∀ y,S y → 0≤f y) (s : 2*A≤1) (j : Entire p)
    (u : ∀ i,p i≤B) (v : Represents p F) :
    ∃ G, Book S δ n G (2*B) ∧
    ∀ y,S y → F (f y)=p 0+f y*(p 1+f y*G y) := by
  obtain ⟨X,x⟩:=j.offset.realize hc
  obtain ⟨G,g,q⟩:=splitSeries hc h low s j.offset (fun i => u (i+1)) x.val
  refine ⟨G,g,?_⟩
  intro y w
  have z:=transferOffset j v x.val (low y w)
  have b : (X (f y)).v=p 1+f y*G y := q y w
  rw [z,b]

theorem normalize (p : Book S δ n f (2*B)) (b : 0<B) :
    ∃ g, Book S δ n g 2 ∧ ∀ y,B*g y=f y := by
  have e:=Field.mul_inv_cancel (show B≠0 by grind)
  have u:=p.scale B⁻¹
  rw [normPos (le_of_lt (inv_pos_iff.mpr b)),show B⁻¹*(2*B)=2 by grind] at u
  exact ⟨_,u,fun y => by grind⟩

end Optical.Taper

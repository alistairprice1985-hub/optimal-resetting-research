import BridgeReal
import BridgeRaw
import BridgeInner
import BridgePartition
import BridgeEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {m : Nat → R → R}
variable {M : R} {f : Map R}

theorem Raw.path (u : Raw q r n) (hk : 0 < K) (d : Moments.Ladder m (n+1))
    (v : ∀ b, 0 < b → mean q (real (K*b))=real (m 0 b)) :
    ∃ f, Path q f m n K := by
  obtain ⟨f,h⟩ := u.slit
  exact ⟨f,fun z p => h _ (slitSq p),
    scaledRestriction hk (fun z p => (h z p).diff) d v⟩

theorem Raw.gapped (u : Raw q (Z^2) n) (hc : CompleteUnit R)
    (a : Path q f m n K) (p : Reference q (Z^2) M) (pm : 0 < M)
    (o : Outer (sq (H Z M f)) m n K Z M) (ha : 1 ≤ A) (b : Blocks q A D) :
    Gapped (sq (H Z M f)) m n K Z M A D := by
  intro t ht z
  obtain ⟨i,j,s,h⟩ := b.partition hc ha ht
  obtain ⟨J,dJ,l⟩ := u.lift ht s
  obtain ⟨G,g⟩ := l.inner p a ht z s pm o
  exact ⟨i+j,G,h,g⟩

theorem Path.normal (a : Path q f m n K) (hk : 0 < K) (pm : 0 < m 0 r)
    (scale : Z^2=K*r) (hz : 0 < Z) (l : m 0 r ≤ 2*r*(jet m r).d) :
    1 ≤ 4*sq (H Z (m 0 r) f) Z 0 := by
  apply normalization (J:=jet m r) pm l
  have eq := a.realValue hk pm scale hz scale
  change (m 0 r)^2*_= (r * (-(m 1 r)))^2
  rw [eq]
  grind

#print axioms Raw.gapped

end Bridge

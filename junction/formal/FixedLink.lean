import FixedDisk
import FixedAltitude
import BridgeDetection
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R} {u τ : Nat → R} {m : Nat → R → R} {L : R}


variable [Euclidean R] {f : Map R}


/-- Positive axis values and a slit-plane germ suffice to transfer
the order budget to the lower disk. -/
theorem levelLink (hc : CompleteUnit R) (hk : 0<K)
    (h : ∀ v, Slit v → Germ (n+3) f v)
    (eq : ∀ b, 0<b → f (real (K*b))=real (m 0 b-L))
    (d : Count.Disk Z a a 0 r) (band : Count.Band u n a Z)
    (l : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b τ)
    (s : Count.Scaled τ u n K) (level : ∀ i, i<n → m 0 (τ i)=L) :
    Interior (sq (fun z => f (z*z))) Z r u n ∧
    ∀ x y, 0<x → Cont (sq (fun z => f (z*z))) x y := by
  let G : Map R := fun z => f (z*z)
  have g : ∀ x y, 0<x → Germ (n+3) G ⟨x,y⟩ :=
    fun x y p => (h _ (slitSq (u:=⟨x,y⟩) p)).comp
      (g:=fun z => z*z) (Germ.id.mul Germ.id)
  refine ⟨commonLevel hc hk l roots s (fun i e => lt_of_lt_of_le d.pos (band i e).1)
    level ⟨fun x z t => (g x z (diskRegion d (le_of_lt t)).1).taylor,?_⟩,
      fun x y p => (g x y p).cont.here.squared⟩
  intro x px _
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro X b' j _ v
  have pb : 0<b' := (mul_lt_mul_iff_of_pos_left hk).mp (by
    have := square (show 0<X by grind)
    rw [←v]; grind)
  change sqn (f (real X*real X)) ≤ _
  rw [show real X*real X=real (K*b') by apply ext <;> simp <;> grind,eq _ pb,
    sqnReal,Semiring.one_mul]
  exact le_refl _

#print axioms levelLink

end Bridge

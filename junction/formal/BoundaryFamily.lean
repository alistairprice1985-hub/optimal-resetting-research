import BoundaryPrimitive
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

theorem chooseMesh (hc : CompleteUnit R) (hx : 0<X) (hk : 0<K) (he : 0<e) (k : Nat) :
    ∃ n : Nat, Enough n X K e ∧ K*mesh n X*(k:R)≤e := by
  obtain ⟨j,a,_⟩:=degree hc hx hk he
  obtain ⟨i,b,_⟩:=DiskProof.stepCount hc he
    (mul_pos (mul_pos hk hx) (cast_pos k))
  refine ⟨j+i,?_,?_⟩
  · unfold Enough at *
    have z:=mul_le_mul_of_nonneg_right
      (Bern.castLe (show j+1≤j+i+1 by omega) (R:=R)) (sq_nonneg (a:=e))
    grind
  apply (mul_le_mul_iff_of_pos_right (cast_pos (R:=R) (j+i))).mp
  have q:=mul_le_mul_of_nonneg_right (Bern.castLe (show i≤j+i+1 by omega)) (le_of_lt he)
  have v:=mul_le_mul_of_nonneg_left (Bern.castLe (show k≤k+1 by omega)) (le_of_lt (mul_pos hk hx))
  rw [show K*mesh (j+i) X*(k:R)*((j+i+1:Nat):R) =
    K*(mesh (j+i) X*((j+i+1:Nat):R))*(k:R) by grind,Bern.mesh_eq]
  grind

variable {A₀ : (Nat → R) → Prop} {W : (Nat → R) → R → R}
theorem varying (hx : 0<X) (p : ∀ u, A₀ u → Segment (W u) X K)
    (s : ∀ x, Inside X x → Scalar m A₀ (fun u => I (W u) x)) (n k : Nat) :
    UniformOn m A₀ X (fun u => I (paint k n X (W u))) := by
  have c (i : Nat) (j : i≤n+1) : Scalar m A₀ (fun u => pinned k n X (W u) i) :=
    ((s _ (point_range hx j)).sub
      (s _ (point_range hx (n:=n) (i:=min i k) (by omega)))).add (Scalar.const _)
  have h:=Bern.curve (F:=fun u => pinned k n X (W u)) (n:=n+1) hx c
  intro u a e b
  obtain ⟨d,t,v⟩:=h u a e b
  refine ⟨d,t,?_⟩
  intro q g r x l
  dsimp only
  rw [integral (p u a) k n l,integral (p q g) k n l]
  exact v q g r x l

theorem approx (hc : CompleteUnit R) (hx : 0<X) (hk : 0<K) (he : 0<e) (k : Nat) :
    ∃ n : Nat, ∀ w, Segment w X K → nearWeight X e w (paint k n X w) := by
  have h : 0<e/2:=by grind
  obtain ⟨n,q,v⟩:=chooseMesh hc hx hk h k
  exact ⟨n,fun _ p => by
    have a:=primitiveClose p h q v
    rw [show e/2+e/2=e by grind] at a
    exact a⟩

#print axioms approx
#print axioms varying
end Boundary

end Optical.Taper

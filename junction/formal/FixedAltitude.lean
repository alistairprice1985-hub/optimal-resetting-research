import DiskBlaschke
import DiskInputs
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R} {u τ : Nat → R} {m : Nat → R → R} {L : R}



theorem OrderBound.weaken {f : R → R} (h : OrderBound f a (k+1)) :
    OrderBound f a k := by
  obtain ⟨δ,C,p,q,v⟩ := h
  obtain ⟨e,t,u,h'⟩ := smaller p (zero_lt_one (R:=R))
  refine ⟨e,C,t,q,?_⟩
  intro b l h1
  refine le_trans (v b l (by grind)) (mul_le_mul_of_nonneg_left ?_ (le_of_lt q))
  rw [Semiring.pow_succ (b-a) k]
  have z := mul_pos (show 0<1+a - b by grind) (show 0<1+(b-a) by grind)
  have := mul_nonneg (sq_nonneg (a:= (b-a)^k)) (le_of_lt z)
  grind

/-- A stationary multiset lying at one level is also a multiset of
zeros of the centered mean. The extra order is not needed. -/
theorem commonLevel (hc : CompleteUnit R) (hk : 0<K)
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b τ)
    (s : Count.Scaled τ u n K) (p : ∀ i, i<n → 0<u i)
    (level : ∀ i, i<n → m 0 (τ i)=L)
    (l : Traced F (fun t => m 0 t-L) K Z r n) : Interior F Z r u n := by
  intro x y h
  apply (l.jets x y h).series (mult_le _ _ _ _)
  rcases multAxis u x y n with a|a
  · exact Or.inl a
  refine Or.inr ⟨a,?_⟩
  subst y
  intro j hj
  obtain ⟨i,z,q,e⟩ := repeatOrder hc hk d roots s hj
  have t := p i z
  rw [q] at t
  have eq := s i z
  rw [q] at eq
  have dv : Moments.Der (fun r => m 0 r-L) (fun w => (-1)*m 1 w) := by
    have u := (d 0 (by omega)).sub (Moments.Der.const L)
    rw [show (fun x => -((0+1:Nat):R)*m (0+1) x - 0)=(fun w => (-1)*m 1 w) by
      funext w; rw [Semiring.natCast_succ,Semiring.natCast_zero]; grind] at u
    exact u
  have l0 : m 0 (τ i)-L=0 := by have := level i z; grind
  have g := raiseOrder hc (roots.range _ z).1 l0 dv e (by grind)
  exact (l.link x t h).order t hk eq g.weaken

#print axioms commonLevel

end DiskProof

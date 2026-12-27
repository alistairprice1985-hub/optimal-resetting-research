import WitnessSide
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable {m g : Table R} {u ν : Nat → R} {φ : R → R}

def Slow [Euclidean R] (m : Table R) (n : Nat) (K Z A D : R) :=
  ∃ (a b c L : R) (g : Table R) (f : Map R) (h : Nat),
    (h:R) ≤ A*D ∧ PhysicalLow m g n b K c L ∧
      (Direct m g f K Z a A n h ∨ ∃ S, Indirect m S f K Z a A n h)

theorem cutoff (ha : 12800≤A) (p : 0<a) (l : 32000*K*b=1)
    (s : 32000*a^2=1 ∨ 1024000*a^2=1) :
    1 ≤ A^2*a ∧ a^2 ≤ K*b := by
  have a1 : a^2 ≤ K*b := by rcases s with h|h <;> grind
  have z : 1 ≤ 1024*a := by
    by_cases q : 1024*a < 1
    · have := mul_pos (show 0 < 1-1024*a by grind) (show 0 < 1+1024*a by grind)
      rcases s with h|h <;> grind
    grind
  have a2 := Moments.pow_le (show (0:R)<12800 by grind) ha 2
  have := mul_le_mul_of_nonneg_right (show 1024 ≤ A^2 by grind) (le_of_lt p)
  exact ⟨by grind,a1⟩

theorem Slow.long [Euclidean R] (h : Slow m n K Z A D) (hc : CompleteUnit R)
    (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D) : Long m n K Z A D := by
  obtain ⟨a,b,c,L,g,f,h,eh,l,t⟩ := h
  rcases t with d|⟨S,d⟩
  · obtain ⟨v,e⟩ := d.detect hc hk ha hd eh l.renewal
    obtain ⟨_,_,_,_,_,_,p,_⟩ := d.data
    obtain ⟨q,u⟩ := cutoff ha v.scale.1 l.cutoff (Or.inl p)
    exact ⟨a,b,c,L,g,f,K^2,q,u,l,v,square (by grind),Or.inl e⟩
  obtain ⟨v,w,p,e⟩ := d.detect hc hk ha hd eh
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,t,_⟩ := d.data
  obtain ⟨q,u⟩ := cutoff ha v.scale.1 l.cutoff (Or.inr t.sigma)
  exact ⟨a,b,c,L,g,f,w,q,u,l,v,p,Or.inr ⟨S,d.path.1,d.path.2,e⟩⟩

def AtCrossing [Euclidean R] (m : Table R) (n : Nat) (r K Z A D : R) :=
  ∃ q, Reference q (Z^2) (m 0 r) ∧ Raw q (Z^2) n ∧
    (∀ b, 0 < b → mean q (real (K*b))=real (m 0 b)) ∧
    (Blocks q A D ∨ Slow m n K Z A D)

/-- The lower complex witness is now proved in both slow cases.
    No lower bound for the detector or for an analytic supremum
    occurs among the assumptions. -/
theorem full (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 12800 ≤ A) (hd : 1 ≤ D)
    (s : SpectrumData K ν φ) (path : ∀ r, 0 < r → RealData m r (φ r))
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (input : ∀ [Euclidean R], ∀ r Z, 0 < r → 1 ≤ K*r → r ≤ 384 → 2*φ r = 3 →
      Z^2 = K*r → 1 ≤ Z → AtCrossing m n r K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  apply Bridge.full hc hk ha hd s path d roots
  intro _ r Z p l h e q z
  obtain ⟨u,v,w,t,g⟩ := input r Z p l h e q z
  refine ⟨u,v,w,t,?_⟩
  rcases g with b|b
  · exact Or.inl b
  exact Or.inr (b.long hc hk ha hd)

#print axioms full

end Witness

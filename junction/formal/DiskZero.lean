import DiskHole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F : Plane R} {P Q : Nat → Plane R}

def Vanishes (F : Plane R) (x : R) (k : Nat) :=
  ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ X, x < X → X < x+δ → F X 0 ≤ C*((X-x)^k)^2

theorem flat (p : Cont F x 0)
    (e : ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ h, 0 < h → h < δ → F (x+h) 0 ≤ C*h^2) :
    F x 0 ≤ 0 := by
  obtain ⟨δ,C,t,z,m⟩ := e
  by_cases a : 0 < F x 0
  · obtain ⟨s,u,v,_⟩ := smaller a a
    obtain ⟨d,pd,l⟩ := p.lower v
    obtain ⟨j,h,g,k⟩ := smaller t pd
    obtain ⟨b,b1,b2,b3⟩ := smaller (zero_lt_one (R:=R)) (mul_pos u (inv_pos_iff.mpr z))
    obtain ⟨w,w1,w2,w3⟩ := smaller h b1
    have y := (lt_mul_inv_iff_mul_lt _ _ z).mp b3
    have := mul_lt_mul_of_pos_right w3 z
    have := mul_pos (mul_pos z w1) (show 0 < 1-w by grind)
    have := m w w1 (by grind)
    have := l (x+w) 0 (by unfold Close; grind) (center pd 0)
    grind
  grind

theorem leadZero (h : Ladder P Q x 0 k)
    (id : Near x 0 (fun i j => F i j = norm (P 0) (Q 0) i j))
    (e : Vanishes F x (k+1)) : P k x 0 = 0 ∧ Q k x 0 = 0 := by
  have ⟨p,q⟩ := (h.cont k (by omega)).at
  have d : norm (P k) (Q k) x 0 ≤ 0 := by
    apply flat (p.sq.add q.sq)
    obtain ⟨δ,C,t,z,m⟩ := e
    obtain ⟨r,a,b⟩ := id.and (h.divide k (by omega))
    obtain ⟨v,v1,v2,v3⟩ := smaller t a
    refine ⟨v,C,v1,z,?_⟩
    intro w pw mw
    obtain ⟨e1,e2⟩ := b (x+w) 0 (by unfold Close; grind) (center a 0)
    have n := m (x+w) (by grind) (by grind)
    rw [e1,e2,show x+w-x=w by grind,show w^2+((0:R)-0)^2=w^2 by grind,
      Moments.pow_mul_exp,Nat.mul_comm 2 k,←Moments.pow_mul_exp,Semiring.pow_succ w k] at n
    apply (mul_le_mul_iff_of_pos_left (square (Moments.power_pos pw k))).mp
    exact le_trans n (by grind)
  have z : ∀ a : R, a^2 ≤ 0 → a=0 := by
    intro a m
    by_cases g : 0 < a
    · have := square g; grind
    by_cases t : a < 0
    · have := square (show 0 < -a by grind); grind
    grind
  unfold norm at d
  have := sq_nonneg (a:=P k x 0)
  have := sq_nonneg (a:=Q k x 0)
  exact ⟨z _ (by grind),z _ (by grind)⟩

/-- Finite local Taylor data of a holomorphic square modulus. The
    coefficients are unrestricted. -/
def TaylorData (F : Plane R) (x y : R) (n : Nat) :=
  ∃ P Q : Nat → Plane R, Near x y (fun i j => F i j = norm (P 0) (Q 0) i j) ∧
    (∀ j, j < n+3 → Near x y (Step P Q x y j)) ∧
    (∀ j, j ≤ n → Near x y (fun i k => Cont (P (j+3)) i k ∧ Cont (Q (j+3)) i k))

theorem TaylorData.series (h : TaylorData F x y n) (kn : k ≤ n)
    (ord : k = 0 ∨ (y = 0 ∧ ∀ j, j < k → Vanishes F x (j+1))) :
    Series F x y k := by
  obtain ⟨P,Q,e,t,l⟩ := h
  refine ⟨P,Q,⟨fun _ v => t _ (by omega),l k kn,?_⟩,e⟩
  intro j hj
  have s : y = 0 ∧ ∀ j, j < k → Vanishes F x (j+1) := ord.resolve_left (by omega)
  obtain ⟨rfl,v⟩ := s
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have w : Ladder P Q x 0 j :=
      ⟨fun _ u => t _ (by omega),l j (by omega),fun i o => ih i o (by omega)⟩
    exact leadZero w e (v j hj)

#print axioms TaylorData.series

end DiskProof

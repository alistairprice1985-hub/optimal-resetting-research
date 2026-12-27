import TaperNodes
import TaperPad
import TaperLedger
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

theorem padNonneg (l : 0≤y) (q : 0≤d) (i : Nat) : 0≤read (pad d i) (2*i) y := by
  induction i with
  | zero => exact le_refl _
  | succ i ih =>
    rw [pad,show 2*(i+1)=2*i+1+1 by omega,readStep,
      show drop (put (((i+1:Nat):R)*d) (put (((i+1:Nat):R)*d) (pad d i)))=
      put (((i+1:Nat):R)*d) (pad d i) from rfl,readStep]
    change 0≤((i+1:Nat):R)*d+y*(((i+1:Nat):R)*d+y*read (pad d i) (2*i) y)
    have t:=mul_nonneg (cast_nn (R:=R) (i+1)) q
    exact plus0 t (mul_nonneg l (plus0 t (mul_nonneg l ih)))

def Trace (S : R → Prop) (δ : R) (τ : Nat → R) (n m : Nat) (f : R → R) (B C : R) :=
  ∃ p : Nat → R,stop (n+m) p ∧ Edge p C (16+32*δ*(m:R)) ∧
    ∀ y,S y → ∃ X, 1≤2*X ∧ (0≤y → X≤6+8*(n:R)) ∧ f y+B+(1-y)*C=(1-y)^2*read p (n+m) y+chain τ m y*X

theorem Trace.last (k₀ : 0<k) (l : ∀ y,S y → y≤1)
    (z : 4*δ*((2*k:Nat):R)≤1) (h : Book S δ 0 f H) (m : Ledger δ (2*k) H B C) :
    Trace S δ τ (2*k) 0 f B C := by
  have k₁ : 0<(k:R) := by
    cases k with
    | zero => omega
    | succ k => rw [Semiring.natCast_succ];have := cast_nn (R:=R) k;grind
  obtain ⟨d,u⟩ := splitBy k₁ C
  have e : ((2*k:Nat):R)=2*(k:R) := by grind
  have d₀ : 0≤d := (mul_le_mul_iff_of_pos_left k₁).mp (by have := m.left;grind)
  have d₁ : d≤16 := (mul_le_mul_iff_of_pos_left k₁).mp (by have := m.right;grind)
  have j:=padEdge d k
  rw [u,normPos d₀] at j
  refine ⟨pad d k,padStop d k,j.loose (by rw [Semiring.natCast_zero];grind),?_⟩
  intro y w
  have a:=mul_le_mul_of_nonneg_left (padValue d₀ k y) (show 0≤1-y by have := l y w;grind)
  rw [u] at a
  have t:=m.lower
  have := h.bound w
  refine ⟨f y+B+(1-y)*C-(1-y)^2*read (pad d k) (2*k) y,?_,?_,?_⟩
  · grind
  · intro r
    have :=mul_nonneg (sq_nonneg (a:=1-y)) (padNonneg r d₀ k)
    have :=mul_nonneg r m.left
    have :=m.right;have :=m.upper
    grind (ematch := 0)
  rw [chain,Nat.add_zero];grind

theorem Trace.push (t : Nodes S δ τ (m+1))
    (p : (1-τ 0)*u=B+f (τ 0)) (q : (1-τ 0)*v=C+u)
    (s : ∀ y,S y → f y=f (τ 0)+(y-τ 0)*g y)
    (e : norm ((1-τ 0)*v-C)≤8)
    (h : Trace S δ (drop τ) n m g u v) :
    Trace S δ τ n (m+1) f B C := by
  obtain ⟨l,a,b,c⟩:=h
  have k:=t.small
  rw [Semiring.natCast_succ] at k
  refine ⟨_,consStop a v (τ 0),?_,?_⟩
  · rw [Semiring.natCast_succ];exact Edge.propagate t.left k t.head.2 e b
  intro y w
  obtain ⟨X,r,z,d⟩:=c y w
  refine ⟨X,r,z,?_⟩
  rw [Nat.add_succ,consRead a,chain]
  exact combine p q (s y w) d

end Optical.Taper

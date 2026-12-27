import WitnessLarge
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

variable [Euclidean R] {f : Map R} {d' : SeqR R}

/-- Geometrically small coefficients suffice for a contradiction. -/
def Quiet (d : SeqR R) (N : Nat) (B : R) :=
  ∃ t, 0 < t ∧ 2*t=1 ∧ ∀ i, i ≤ N → Abs (d i) (B*t^i)

theorem Quiet.small (h : Quiet d' N B) : Small d' N B := by
  obtain ⟨t,p,e,l⟩ := h
  have v := (l 0 (by omega)).nn
  rw [Semiring.pow_zero,Semiring.mul_one] at v
  intro i hi
  have q := Moments.pow_le p (show t≤1 by grind) i
  rw [Semiring.one_pow] at q
  exact (l i hi).up (by have := mul_le_mul_of_nonneg_left q v; grind)

theorem quietGeom (_p : 0 < B) (h : 64^N*E ≤ B) (e : 0 ≤ E)
    (q : 2*t=1) (l : i≤N) : E*32^i ≤ B*t^i := by
  have z := High.pow_mono (show (1:R) ≤ 64 by grind) l
  have u := mul_le_mul_of_nonneg_right z e
  have v := mul_le_mul_of_nonneg_right (show 64^i*E ≤ B by grind)
    (High.pow_nn (show 0≤t by grind) i)
  rw [show 64^i*E*t^i=E*(64^i*t^i) by grind,←Moments.pow_mul_base,
    show 64*t=32 by grind] at v
  exact v

def Anchor (f : Map R) (s L : R) (p : Nat) :=
  ∃ u, 4*mag (u-real s) ≤ s ∧ L^2 ≤ 2^p*sqn (f u)

theorem shrink (x : C R) (p : 0 < B) (e : L^2 ≤ 2^k*B^2)
    (l : ¬L^2 ≤ 2^(k+12*N)*sqn x) :
    64^N*mag x ≤ B := by
  apply sq_le (le_of_lt p)
  apply (mul_le_mul_iff_of_pos_left (Moments.power_pos (show (0:R)<2 by grind) k)).mp
  rw [Moments.pow_mul_base,magSq,←Semiring.mul_assoc]
  have z : ((64:R)^N)^2=(2:R)^(12*N) := by
    rw [show (12*N)=2*(6*N) by omega,Nat.mul_comm 2,
      ←Moments.pow_mul_exp (2:R) (6*N) 2,←Moments.pow_mul_exp (2:R) 6 N,show (2:R)^6=64 by grind]
  rw [z,←Semiring.pow_add]
  unfold sqn at l
  grind

theorem smallDisk (hr : 4*r=s) (hs : 0<s) (z : C R)
    (l : sqn (z-real s) ≤ r^2) :
    4*mag (z-real s) ≤ s ∧ Slit z := by
  have t := sq_le (show 0≤r by grind) (show mag (z-real s)^2 ≤ r^2 by rw [magSq]; exact l)
  have u : s-z.re ≤ mag (z-real s) := by
    have e := (magRe (z-real s)).1
    simp only [subRe,realRe] at e
    grind
  exact ⟨by grind,Or.inl (by grind)⟩

theorem Coefficients.anchor (c : Coefficients f s N d') (hc : CompleteUnit R) (hs : 0<s)
    (a : ∀ z, Slit z → Germ (n+3) f z)
    (p : 0 < B) (e : L^2 ≤ 2^k*B^2) (large : ¬Quiet d' N B) :
    Anchor f s L (k+12*N) := by
  apply Classical.byContradiction
  intro h
  let r := s*(4:R)⁻¹
  have v : 4*r=s := by unfold r; have := Field.mul_inv_cancel (show (4:R)≠0 by grind); grind
  let E := (64^N:R)⁻¹*B
  have hp := Moments.power_pos (show (0:R)<64 by grind) N
  have z : 64^N*E=B := by
    unfold E
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have w : Uniform s r E f := by
    intro u l
    have y := (smallDisk v hs _ l).1
    apply (mul_le_mul_iff_of_pos_left hp).mp
    rw [z]
    exact shrink _ p e (fun g => h ⟨u,y,g⟩)
  have onDisk : On s r f := fun u l =>
    (a _ (smallDisk v hs _ l).2).cut (by omega)
  let t := (2:R)⁻¹
  have q : 2*t=1 := Field.mul_inv_cancel (by grind)
  apply large
  refine ⟨t,by grind,q,?_⟩
  intro i hi
  have m := c.cauchy hc hs (by grind) onDisk w (show r*32=8*s by grind) i hi
  exact m.up (quietGeom (N:=N) p (by rw [z]; exact le_refl _) (le_trans (magNN _) (centerSize w)) q hi)

#print axioms Coefficients.anchor

end Witness

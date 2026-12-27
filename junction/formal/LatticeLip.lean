import Lattice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

theorem polyLip (p : Nat → R) (m : Nat) (i : mag u≤1) (j : mag v≤1)
    (l : mag (u-v)≤δ) :
    mag (valP p m u-valP p m v)≤(m:R)*cost p m*δ := by
  have d := le_trans (magNN _) l
  induction m generalizing p with
  | zero => rw [valP,valP,magIdent,cost];grind
  | succ m ih =>
    have h := cnorm (cprod i (ih (drop p))) (cprod l (size (drop p) m j))
    rw [valP,valP,cost,Semiring.natCast_succ,
      show ∀ r x y:C R,r+u*x-(r+v*y)=u*(x-y)+(u-v)*y by
        intros;apply Bridge.ext <;> simp <;> grind]
    have := mul_nonneg (mul_nonneg (cast_nn (R:=R) m) (normNN (p 0))) d
    have := mul_nonneg (normNN (p 0)) d
    exact le_trans h (by grind)

structure Pair (u v U V : C R) (D δ r : R) : Prop where
  one : 1≤D
  small : 0≤δ
  nn : 0≤r
  disks : mag u≤1 ∧ mag v≤1 ∧ mag U≤1 ∧ mag V≤1
  fst : mag (U-u)≤δ
  snd : mag (V-v)≤δ
  base : mag (u-v)≤D*r
  alt : mag (U-V)≤D*r
  inc : mag ((U-u)-(V-v))≤δ*r

def err (p : Nat → R) (m : Nat) (U u : C R) := valP p m U-valP p m u

theorem pairIdentity (x y X Y : C R) (s : R) :
    ((real s+U*X)-(real s+u*x))-((real s+V*Y)-(real s+v*y))=
      u*((X-x)-(Y-y))+(u-v)*(Y-y)+(U-u)*(X-Y)+((U-u)-(V-v))*Y := by
  apply Bridge.ext <;> simp <;> grind

theorem Pair.poly (h : Pair u v U V D δ r) (p : Nat → R) (m : Nat) :
    mag (err p m U u-err p m V v)≤(m:R)^2*cost p m*D*δ*r := by
  obtain ⟨a,b,c,d⟩ := h.disks
  have o := h.one
  have i := h.small
  have j := h.nn
  induction m generalizing p with
  | zero => simp only [err,valP,magIdent,cost];grind
  | succ m ih =>
    have g := cprod a (ih (drop p))
    have z := cprod h.base (polyLip (drop p) m d b h.snd)
    have l := cprod h.fst (polyLip (drop p) m c d h.alt)
    have y := cprod h.inc (size (drop p) m d)
    have k := cnorm (cnorm (cnorm g z) l) y
    unfold err at *
    rw [valP,valP,valP,valP,pairIdentity,cost,Semiring.natCast_succ]
    have s := mul_nonneg i j
    have := mul_le_mul_of_nonneg_right o (mul_nonneg (costNN (drop p) m) s)
    have := mul_nonneg (mul_nonneg (sq_nonneg (a:=(m:R)+1)) (normNN (p 0)))
      (mul_nonneg (show 0≤D by grind) s)
    exact le_trans k (by grind)

#print axioms Pair.poly

end Optical.Lattice

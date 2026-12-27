import LatticeTolerance
import LatticeDifference
import LatticeSample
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

variable {P Q M M' : C R}

variable {Z : C R}
theorem localError (c : Clock a h n) (g : Size p m n γ) (f : Fine m h B γ α)
    (w : Pair u v U V (16*B) (600*h*B^3) r) :
    mag (err p m U u)≤α ∧ mag (err p m U u-err p m V v)≤α*r := by
  have i := initialCost c g
  have j := w.small
  have y := w.nn
  have l := w.one
  obtain ⟨e,b₁,d,b₂⟩ := w.disks
  constructor
  · apply le_trans (polyLip p m d e w.fst)
    have := mul_le_mul_of_nonneg_right i (mul_nonneg (cast_nn m) j)
    have := f.point
    grind
  apply le_trans (w.poly p m)
  have := mul_le_mul_of_nonneg_right i (mul_nonneg (sq_nonneg (a:=(m:R)))
    (mul_nonneg (show 0≤16*B by grind) (mul_nonneg j y)))
  have := mul_le_mul_of_nonneg_right f.pair y
  grind

theorem truncateError (hc : CompleteUnit R) (c : Clock a h n) (g : Size p m n γ)
    (d : Deep k x h B γ α) (q : x<1) (e : mag W≤x) (l : mag Z≤x)
    (o : 0≤r) (w : mag (W-Z)≤8*h*B*r) (j : 2*k≤N) :
    mag (err p m (delayMap a W) u-(valP (synth a p m) (N+1) W-valP p m u))≤α ∧
    mag ((err p m (delayMap a W) u-(valP (synth a p m) (N+1) W-valP p m u))-
         (err p m (delayMap a Z) v-(valP (synth a p m) (N+1) Z-valP p m v)))≤α*r := by
  unfold err
  rw [show ∀ a b c:C R,a-b-(c-b)=a-c by intros;apply Bridge.ext <;>simp <;>grind,
      show ∀ a b c:C R,a-b-(c-b)=a-c by intros;apply Bridge.ext <;>simp <;>grind]
  obtain ⟨i,s⟩ := synthesis hc c g
  have y := s W (lt_of_le_of_lt e q)
  have z := s Z (lt_of_le_of_lt l q)
  have t : 0<17*γ := by have := g.pos;grind
  constructor
  · apply le_trans (y (N+1))
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_trans (powWeak (magNN _) e (N+1)) (decayPow (le_trans (magNN _) e)
      (le_of_lt q) (show k≤N+1 by omega))) (le_of_lt t)) d.point
  apply (mul_le_mul_iff_of_pos_left (show 0<1-x by grind)).mp
  apply le_trans (limitTail hc e l q w j _ t i y z)
  have := mul_le_mul_of_nonneg_right d.pair o
  grind

theorem assemble {p q y w : C R} (b : 1≤B) (t : 6*B*α≤ε) (s : 0≤α) (o : 0≤r)
    (l : mag (z-real 1)≤2*B*r) (a : mag U≤α) (i : mag (U-V)≤α*r)
    (c : mag (U-(p-y))≤α) (d : mag ((U-(p-y))-(V-(q-w)))≤α*r) (h : w=real 0) :
    mag (z*(real 1+p)-(real 1+q)-(z*(real 1+y)-real 1))≤ε*r := by
  have k : mag (p-y)≤2*α := by
    rw [show p-y=U-(U-(p-y)) by apply Bridge.ext <;>simp <;>grind]
    exact le_trans (magSub _ _) (by grind)
  have j : mag ((p-y)-(q-w))≤2*α*r := by
    rw [show p-y-(q-w)=U-V-(U-(p-y)-(V-(q-w))) by apply Bridge.ext <;>simp <;>grind]
    exact le_trans (magSub _ _) (by grind)
  rw [show z*(real 1+p)-(real 1+q)-(z*(real 1+y)-real 1)=
      (z-real 1)*(p-y)+((p-y)-(q-w)) by rw [h];apply Bridge.ext <;>simp <;>grind]
  have := mul_le_mul_of_nonneg_right t o
  have := mul_le_mul_of_nonneg_right b (mul_nonneg s o)
  exact le_trans (cnorm (cprod l k) j) (by grind)

theorem compare (hc : CompleteUnit R) (c : Clock a h n) (g : Size p m n γ)
    (f : Fine m h B γ α) (d : Deep k x h B γ α) (q : x<1)
    (e : mag W≤x) (l : mag Z≤x) (o : 0≤r) (w : Samples h B r P Q W Z)
    (j : 2*k≤N) (b : 1≤B) (t : 6*B*α≤ε) (s : 0≤α) (z₁ : mag (z-real 1)≤2*B*r)
    (i : Chart 1 P u) (y : Chart 1 Q v) (a₁ : valP p m v=real 0) :
    mag (z*(real 1+valP (synth a p m) (N+1) W)-(real 1+valP (synth a p m) (N+1) Z)-
      (z*(real 1+valP p m u)-real 1))≤ε*r := by
  have u₁ := localError c g f (w.toPair c b i y o)
  have v₁ := truncateError (u:=u) (v:=v) hc c g d q e l o w.dist j
  exact assemble b t s o z₁ u₁.1 u₁.2 v₁.1 v₁.2 a₁
#print axioms compare
end Optical.Lattice

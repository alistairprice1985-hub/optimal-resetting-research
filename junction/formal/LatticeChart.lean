import LatticeCayley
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

theorem idealError (y : Chart 1 P u) (w : Chart a M U) :
    (U-u)*(real 1+real a*M)=(M-P)*(real 1-u)+real (1-a)*M*u := by
  rw [show (U-u)*(real 1+real a*M)=U*(real 1+real a*M)-u*(real 1+real a*M) by
      apply Bridge.ext <;> simp <;> grind,w.eq]
  have i := congrArg C.re y.eq
  have j := congrArg C.im y.eq
  apply Bridge.ext <;> simp at i j ⊢ <;> grind

theorem idealPair (y : Chart 1 P u) (w : Chart a M U)
    (y' : Chart 1 Q v) (w' : Chart a M' V) :
    ((U-u)-(V-v))*(real 1+real a*M)=
      ((M-P)-(M'-Q))*(real 1-u)-(M'-Q)*(u-v)+
      real (1-a)*((M-M')*u+M'*(u-v))-(V-v)*real a*(M-M') := by
  rw [show ((U-u)-(V-v))*(real 1+real a*M)=
      (U-u)*(real 1+real a*M)-(V-v)*(real 1+real a*M')-(V-v)*real a*(M-M') by
      apply Bridge.ext <;> simp <;> grind,idealError y w,idealError y' w']
  apply Bridge.ext <;> simp <;> grind

structure Node (a h B : R) (P u M U : C R) : Prop where
  exactY : Chart 1 P u
  grid : Chart a M U
  cap : mag M≤4*B
  close : mag (M-P)≤20*h*B^2

theorem subLevel (h : mag u≤1) : mag (real 1-u)≤2 :=
  le_trans (magSub _ _) (by rw [magReal zero_le_one];grind)

theorem Node.small (g : Node a h B P u M U) (c : Clock a h n) (b : 1≤B) :
    mag (U-u)≤48*h*B^2 := by
  apply le_trans (divide g.grid _)
  rw [idealError g.exactY g.grid]
  have i : mag (real (1-a))≤2*h := by
    have l := c.range
    rw [magReal (by grind)];exact l.2.2.2
  have := mul_le_mul_of_nonneg_left (show B≤B^2 by
    have := mul_nonneg (show 0≤B by grind) (show 0≤B-1 by grind);grind) (le_of_lt c.pos)
  exact le_trans (cnorm (cprod g.close (subLevel g.exactY.disk))
    (cprod (cprod i g.cap) g.exactY.disk)) (by grind)

theorem Node.pair (g : Node a h B P u M U) (j : Node a h B Q v M' V)
    (c : Clock a h n) (b : 1≤B) (i : 0≤r)
    (p : mag (P-Q)≤2*B*r) (t : mag (M-M')≤8*B*r)
    (o : mag ((M-P)-(M'-Q))≤40*h*B^2*r) :
    Pair u v U V (16*B) (600*h*B^3) r := by
  obtain ⟨y,l,_,f⟩ := c.range
  have k := g.exactY.change j.exactY zero_le_one (le_refl _)
  have d : mag (u-v)≤4*B*r := by grind
  have z := mul_nonneg (show 0≤B by grind) i
  have w := mul_nonneg (le_of_lt c.pos) (sq_nonneg (a:=B))
  have q := mul_le_mul_of_nonneg_right b w
  have e := mul_nonneg (show 0≤B-1 by grind) (mul_nonneg w i)
  refine ⟨by grind,by grind,i,⟨g.exactY.disk,j.exactY.disk,g.grid.disk,j.grid.disk⟩,
    le_trans (g.small c b) (by grind),le_trans (j.small c b) (by grind),by grind,
    le_trans (g.grid.change j.grid y (le_of_lt l)) (by grind),?_⟩
  apply le_trans (divide g.grid _)
  rw [idealPair g.exactY g.grid j.exactY j.grid]
  have u₁ := cprod o (subLevel g.exactY.disk)
  have u₂ := cprod j.close d
  have u₃ := cprod (show mag (real (1-a))≤2*h by rw [magReal (by grind)];exact f)
    (cnorm (cprod t g.exactY.disk) (cprod j.cap d))
  have u₄ := cprod (cprod (j.small c b) (show mag (real a)≤1 by rw [magReal y];exact le_of_lt l)) t
  have h₁ := le_trans (magSub _ _) (show mag ((M-P-(M'-Q))*(real 1-u))+
    mag ((M'-Q)*(u-v))≤40*h*B^2*r*2+20*h*B^2*(4*B*r) by grind)
  have h₂ := cnorm h₁ u₃
  have := mul_nonneg (show 0≤B-1 by grind) (mul_nonneg (le_of_lt c.pos) z)
  have := mul_nonneg (le_of_lt c.pos) z
  exact le_trans (magSub _ _) (by grind)

#print axioms Node.pair

end Optical.Lattice

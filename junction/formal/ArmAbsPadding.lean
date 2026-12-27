import ArmAbsPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open Tower

def pad (k:Nat) (F:Nat → R) (i:Nat) := if k≤i then F (i-k) else 0
def norm (F:Nat → R) (i:Nat) := (fac (2*i))*F i

theorem cosPad (q:R) (k i:Nat) :
    pulse q (2*k) (2*i)=norm (pad k (Clear.coeffs q)) i := by
  by_cases e:k≤i
  · rw [pulse,if_pos (by omega),norm,pad,if_pos e,Clear.coeffs,show 2*i-2*k=2*(i-k) by omega]
  rw [pulse,if_neg (by omega),norm,pad,if_neg e];grind

theorem sinPad (q:R) (k i:Nat) :
    pulse q (2*k+1) (2*i)=norm (pad (k+1) (odd q)) i := by
  by_cases e:k+1≤i
  · rw [pulse,if_pos (by omega),norm,pad,if_pos e,odd,show 2*i-(2*k+1)=2*(i-(k+1))+1 by omega]
  rw [pulse,if_neg (by omega),norm,pad,if_neg e];grind

theorem sinFirst (q:R) : norm (pad 0 (odd q))=bar q := by
  funext i
  rw [norm,pad,if_pos (Nat.zero_le _),Nat.sub_zero,odd,
    show (fac (2*i+1):R)=((2*i+1:Nat):R)*fac (2*i) from rfl,bar]
  have v := Field.mul_inv_cancel (show ((2*i+1:Nat):R)*fac (2*i)≠0 by
    have := Tower.pos (R:=R) (2*i+1);rw [fac] at this;grind)
  have := Field.mul_inv_cancel (show ((2*i+1:Nat):R)≠0 by have := cast_pos (R:=R) (2*i);grind)
  have := congrArg (fun a:R=>a*(((2*i+1:Nat):R))⁻¹) v
  grind

def op (p q:R) (k:Nat) (F:Nat → R) := four (p^2) (q^2) (norm (pad k F))

theorem holdEven (h : Hold q p) (k i:Nat) :
    Hold (op p q k (Clear.coeffs q) i) (op p q k (Clear.coeffs p) i) := by
  have d := dominant h (2*k) (2*i)
  rw [equation _ _ _ _ (cosPad q k),equation _ _ _ _ (cosPad p k),commute (q^2)] at d
  exact d

theorem holdOdd (hc:CompleteUnit R) (h : Hold q p) (k i:Nat) :
    Hold (op p q k (odd q) i) (op p q k (odd p) i) := by
  cases k with
  | zero =>
    rw [op,op,sinFirst,sinFirst]
    exact primitive hc h _ _ _
  | succ k =>
    have d := dominant h (2*k+1) (2*i)
    rw [equation _ _ _ _ (sinPad q k),equation _ _ _ _ (sinPad p k),commute (q^2)] at d
    exact d

theorem opLin (p q:R) (k i:Nat) (e : ∀ j,U j=x*F j+y*G j) :
    op p q k U i=x*op p q k F i+y*op p q k G i := by
  have v (j:Nat) : norm (pad k U) j=x*norm (pad k F) j+y*norm (pad k G) j := by
    unfold norm pad;split
    · rw [e];grind
    grind
  unfold op four
  simp only [jump,v]
  grind

theorem kernelSigns (hc:CompleteUnit R) (h : Hold q p) (k i:Nat) :
    0≤op p q k (den q p) i ∧ 0≤op p q k (up q p) i ∧
      0≤op p q k (down q p) i ∧ 0≤op p q k (diff q p) i := by
  have := holdEven h k i;have := holdOdd hc h k i
  rw [opLin (F:=Clear.coeffs q) (G:=Clear.coeffs p) (x:=1) (y:=1) p q k i (U:=den q p) (by intro j;rw [den];grind),
      opLin (F:=Clear.coeffs q) (G:=Clear.coeffs p) (x:=1) (y:= -1) p q k i (U:=diff q p) (by intro j;rw [diff];grind),
      opLin (F:=odd q) (G:=odd p) (x:=1) (y:=1) p q k i (U:=up q p) (by intro j;rw [up];grind),
      opLin (F:=odd q) (G:=odd p) (x:=1) (y:= -1) p q k i (U:=down q p) (by intro j;rw [down];grind)]
  unfold Hold at *;grind
end ArmAbs


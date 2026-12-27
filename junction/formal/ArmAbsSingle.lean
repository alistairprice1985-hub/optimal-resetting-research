import ArmAbsSign
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

def pair (q:R) (k:Nat) (F:Nat → R) := jump (q^2) (jump (q^2) (norm (pad k F)))

theorem nonnegPair (l:0<q) (k i:Nat) (h:∀ j,pulse q n (2*j)=norm (pad k F) j) :
    0≤pair q k F i := by
  have a : Dom q q [] [] := fun k i => Hold.pulses (by unfold Hold;grind) i k
  have v : Hold (q-q) (q-q) := by unfold Hold;grind
  have u : Hold (q- -q) (q- -q) := by unfold Hold;grind
  have e := ((((a.next u).next v).next u).next v) n (2*i)
  have w : Hold (pair q k F i) (pair q k F i) := by
    rw [pair,←group q _ _ (group q _ _ h)]
    exact e
  unfold Hold at w;grind

theorem oddPair (hc:CompleteUnit R) (l:0<q) (k i:Nat) : 0≤pair q k (odd q) i := by
  cases k with
  | succ k => exact nonnegPair l _ _ (sinPad q k)
  | zero =>
    rw [pair,sinFirst]
    let f := fun x:R => jump (q^2) (jump (q^2) (bar x)) i
    have d : D f (fun x=>x^(2*i)*(x^2-q^2)^2) := by
      apply ((initial.next (q^2)).next (q^2) i).eq
      intros;grind
    have b (j:Nat) : bar (0:R) j=0 := by rw [bar,Semiring.pow_succ];grind
    exact d.rising hc (by unfold f;simp only [jump,b];grind)
      (fun _ _=>mul_nonneg (Reflect.evenPos _ _) sq_nonneg) (le_of_lt l)

theorem pairLinear (q:R) (k i:Nat) (e:∀ j,U j=x*F j) : pair q k U i=x*pair q k F i := by
  have v (j:Nat) : norm (pad k U) j=x*norm (pad k F) j := by
    unfold norm pad;split
    · rw [e];grind
    grind
  unfold pair
  simp only [jump,v]
  grind

theorem pairSigns (hc:CompleteUnit R) (l:0<q) (v:p=q ∨ p= -q) (k i:Nat) :
    0≤pair q k (den q p) i ∧ 0≤pair q k (up q p) i ∧
      0≤pair q k (down q p) i ∧ 0≤pair q k (diff q p) i := by
  have a (U:Nat → R) (e:∀ j,U j=2*Clear.coeffs q j) : 0≤pair q k U i := by
    rw [pairLinear _ _ _ e];have := nonnegPair l k i (cosPad q k);grind
  have b (U:Nat → R) (e:∀ j,U j=2*odd q j) : 0≤pair q k U i := by
    rw [pairLinear _ _ _ e];have := oddPair hc l k i;grind
  have c (U:Nat → R) (e:∀ j,U j=0) : 0≤pair q k U i := by
    rw [pairLinear q k i (x:=0) (F:=U) (U:=U) (by intro j;rw [e];grind)]
    grind
  have t (i:Nat) : Clear.coeffs p i=Clear.coeffs q i := by
    rcases v with h|h
    · rw [h]
    rw [h,Clear.coeffs,Clear.coeffs,Reflect.powEven]
  refine ⟨a _ (by intro j;rw [den,t];grind),?_,?_,c _ (by intro j;rw [diff,t];grind)⟩
  · rcases v with h|h
    · exact b _ (by intro j;rw [up,h];grind)
    exact c _ (by intro j;rw [up,h,odd,odd,Semiring.pow_succ,Semiring.pow_succ,Reflect.powEven];grind)
  rcases v with h|h
  · exact c _ (by intro j;rw [down,h];grind)
  exact b _ (by intro j;rw [down,h,odd,odd,Semiring.pow_succ,Semiring.pow_succ,Reflect.powEven];grind)
end ArmAbs

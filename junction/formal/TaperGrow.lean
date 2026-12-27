import TaperHigh
import RegGlue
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

open Short.Vol Short.Taylor
variable {J : Kernel L} {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {C₀ S₀ X₀ Y₀ : R → R → R}

theorem sinDown (p : Pair J C₀ S₀) (hr : 0≤r) (hx : Inside L x) :
    x≤S₀ r x ∧ x^3*r+6*x≤6*S₀ r x := by
  have u:=p.sin.upper hr hx 2
  have v:=p.sin.upper hr hx 1
  simp only [Moments.partialSum,term,sinInit,Semiring.pow_zero,
    show r^1=r by rw [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]] at u v
  have t : x^3≤6*coeff J.op (mono 1) x 1:=s1 J x hx
  have :=mul_le_mul_of_nonneg_right t hr
  grind

theorem cosDown (p : Pair J C₀ S₀) (hr : 0≤r) (hx : Inside L x) : 1≤C₀ r x := by
  have u:=p.cos.upper hr hx 1
  simp only [Moments.partialSum,term,cosInit,Semiring.pow_zero] at u
  grind

theorem cosBig (p : Pair J₀ C₀ S₀) (hr : 0≤r) :
    r^2+24≤24*C₀ r 1 := by
  have l:=endpoint (zero_le_one (R:=R))
  have u:=p.cos.upper hr l 3
  simp only [Moments.partialSum,term,cosInit,Semiring.pow_zero,
    show r^1=r by rw [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]] at u
  have v : (1:R)^4≤24*coeff J₀.op (mono 0) 1 2 :=c2 J₀ 1 l
  rw [Semiring.one_pow] at v
  have :=mul_le_mul_of_nonneg_right v (sq_nonneg (a:=r))
  have :=mul_nonneg ((p.cos.entire l).nn 1) hr
  grind

theorem mixed (hb : 0≤b) (hc : 0≤c) (e : b+c=1) (hr : 0≤r)
    (l : b≤s) (m : c≤v) (p : b^3*r+6*b≤6*s) (q : c^3*r+6*c≤6*v) :
    b*c*(12+r)≤12*(s*v) := by
  have p₀ :=mul_le_mul_of_nonneg_right p hc
  have q₀ :=mul_le_mul_of_nonneg_left q hb
  have :=mul_nonneg (show 0≤s-b by grind) (show 0≤v-c by grind)
  have j : 1≤2*(b^2+c^2) := by
    have :=sq_nonneg (a:=b-c)
    rw [show 2*(b^2+c^2)=(b+c)^2+(b-c)^2 by grind,e,Semiring.one_pow]
    grind
  have :=mul_le_mul_of_nonneg_left j (mul_nonneg (mul_nonneg hb hc) hr)
  grind

theorem pathDown (p : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (hr : 0≤r) :
    1≤C₀ r 1 ∧ r^2+24≤24*C₀ r 1 ∧ 1≤S₀ r 1 ∧ c≤C₀ r b*Y₀ r c ∧
    b*c*(12+r)≤12*(S₀ r b*Y₀ r c) := by
  have i:=p.first
  have j:=le_of_lt p.last
  have u:=p.length
  have k : Inside (1:R) b:=⟨i,by grind⟩
  have l:=endpoint (zero_le_one (R:=R))
  obtain ⟨a,d⟩:=sinDown p.full hr k
  obtain ⟨b',e⟩:=sinDown p.suffix hr (endpoint j)
  have :=mulWeak zero_le_one j (cosDown p.full hr k) b'
  exact ⟨cosDown p.full hr l,cosBig p.full hr,(sinDown p.full hr l).1,by grind,
    mixed i j u hr a b' d e⟩

#print axioms pathDown

end Optical.Taper

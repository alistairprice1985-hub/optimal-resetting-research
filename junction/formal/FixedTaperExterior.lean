import FixedTaperHigh
import FixedTaperGuards

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

theorem positiveTerms (l : 0≤s) (m : 0≤v) (a : 0≤A) (j : 0≤u) (k : 0≤w) :
    0≤poly s v A u w := by
  have :=mul_nonneg l j
  have :=mul_nonneg m k
  have :=mul_nonneg (mul_nonneg a j) k
  unfold poly;grind

variable {ε₀ : R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable (F₁ : EndArm G₀ κ₁ X B K e₀ mode) (F₂ : EndArm G₀ κ₂ Y B K e₀ mode)
variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.transfer (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (hr : 0<r) (z : Receipt rev b c a g B C₀ S₀ Y₀ F V M₀) :
    let j := active rev b c a C₀ S₀ Y₀ r
    let k := passive rev b c g C₀ S₀ Y₀ r
    let w := joint b c S₀ Y₀ r
    1≤j ∧ g≤k ∧ 2≤j+k ∧ 12+r≤12*w ∧
      poly j k w (F r) (V r)≤b*a*g*r*M₀ r := by
  have hr₀ := le_of_lt hr
  obtain ⟨e,_,i,l,f⟩ := pathEst path u₀.bp hr₀
  obtain ⟨h₁,_,h₂,h₃⟩ := ordered rev i l u₀.aBounds.1 (le_of_lt u₀.gp)
  have k:=mul_nonneg (le_of_lt u₀.mult) (show 0≤C₀ r 1-1 by grind)
  refine ⟨h₁,h₂,?_,f,?_⟩
  · unfold active passive; have :=u₀.sum;grind (ematch := 0)
  rw [z.clock r hr₀]
  unfold active passive
  grind (ematch := 0)

theorem Setup.largeRate (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (z : Receipt rev b c a g B C₀ S₀ Y₀ F V M₀)
    (hr : 0<r) (big : 24*B<b*a*g*r) : B<b*a*g*M₀ r := by
  have h:=le_of_lt hr
  obtain ⟨_,l,_,_,_⟩:=pathEst path u₀.bp h
  obtain ⟨i,j,_,k,_⟩:=u₀.transfer path hr z
  have p := positiveTerms (le_trans zero_le_one i) (le_trans (le_of_lt u₀.gp) j)
    (show 0≤joint b c S₀ Y₀ r by grind (ematch := 0)) (z.left _ h) (z.right _ h)
  have d:=mul_lt_mul_of_pos_right big hr
  have e:=mul_le_mul_of_nonneg_left l (le_of_lt u₀.mult)
  apply (mul_lt_mul_iff_of_pos_right hr).mp
  rw [show b*a*g*M₀ r*r=b*a*g*r*M₀ r by grind (ematch := 0),z.clock r h]
  unfold active passive at p
  grind (ematch := 0)

theorem Setup.highGuard (hp : Deck (2*n) (64*(t*α)) p)
    (i : 0<α) (j : α≤2) (fee : 2*ε≤t)
    (o : Axis d y x) (hr : 0≤r) (eq : B*r=x^2-1) (l : x≤L) (w : 1≤e₀*x) :
    (x-1)*(1-charge t n)≤F₁.Y p r ∧
    (x-1)*(1-charge t n)≤F₂.Y (fun _ => 0) r := by
  obtain ⟨u,v⟩:=guardPair F₁ F₂ hp o hr eq l w
  have m:=(readBound u₀.growth i j hp o.l o.r).1
  have a:=u₀.growth.spend.1
  have z : 0≤x-1:=by have :=o.range;grind
  have :=mul_le_mul_of_nonneg_left
    (show 1-charge t n≤1+(1+y)*read p (2*n) y-2*ε by unfold charge;grind) z
  have :=mul_le_mul_of_nonneg_left (show 1-charge t n≤1-2*ε by
    have :=u₀.growth.tp;unfold charge;grind) z
  grind

theorem Setup.highRate (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (hp : Deck (2*n) (64*(t*α)) p)
    (i : 0<α) (j : α≤2) (fee : 2*ε≤t)
    (z : Receipt rev b c a g B C₀ S₀ Y₀ (F₁.Y p) (F₂.Y (fun _ => 0)) M₀)
    (o : Axis d y x) (hr : 0<r) (eq : B*r=x^2-1) (l : x≤L)
    (w : 1≤e₀*x) (cost : 10000*(n:R)<d*x) : B<b*a*g*M₀ r := by
  obtain ⟨i₁,i₂,i₃,k,h⟩:=u₀.transfer path hr z
  obtain ⟨u,v⟩:=u₀.highGuard F₁ F₂ hp i j fee o (le_of_lt hr) eq l w
  obtain ⟨x₀,d⟩:=u₀.beyond o.range eq cost
  have c : 0≤charge t n := by
    have :=u₀.growth.tp;have := u₀.growth.spend.1;unfold charge;grind
  have m:=lt_of_lt_of_le (high c u₀.growth.spend.2 d k (le_trans zero_le_one i₁)
    (le_trans (le_of_lt u₀.gp) i₂) i₃ x₀ u v) h
  apply (mul_lt_mul_iff_of_pos_right hr).mp
  rw [eq]
  grind (ematch := 0)

end Optical.Taper.Fixed

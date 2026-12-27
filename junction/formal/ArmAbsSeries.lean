import ArmAbsSign
import ArmAbsModel
import ArmAbsExtract
import VariationPattern
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ : Nat → R → R}
open Variation

def Data.v (d:ArmAbs.Data f) (i:Nat) := d.a i*(den d.q d.p i)⁻¹

theorem Data.expanded (d:ArmAbs.Data f) (i j:Nat) :
    repeated d.a i j=d.v (i+j)*repeated (den d.q d.p) i j := by
  induction i generalizing j with
  | zero =>
    have h := Field.inv_mul_cancel (show den d.q d.p j≠0 by have := d.bp j;grind)
    rw [Nat.zero_add,repeated,repeated,Data.v];grind
  | succ i ih =>
    rw [repeated,repeated,delta,delta,show i+1+j=i+(j+1) by omega,ih]
    grind

theorem Data.incEq (d:ArmAbs.Data f) (i:Nat) :
    d.inc i=(d.v (i+1)-d.v i)*(norm (den d.q d.p) i*norm (den d.q d.p) (i+1)) := by
  have b (i:Nat) : norm d.a i=d.v i*norm (den d.q d.p) i := by
    have := d.expanded 0 i
    rw [Nat.zero_add,repeated,repeated] at this
    rw [norm,norm,this];grind
  rw [Data.inc,wg,b,b];grind

structure Chart (d:ArmAbs.Data f) (X Y:Nat → R → R) : Prop where
  h : ∀ i,Represents (repeated d.a i) (X i)
  g : ∀ i,Represents (repeated (den d.q d.p) i) (Y i)

namespace Chart
variable {d:ArmAbs.Data f}

theorem model (hc:CompleteUnit R) (c:Chart d X₀ Y₀) (lad:∀ n,Ladder m n)
    (eq:∀ x,0<x → f x=m 0 x) : Model X₀ Y₀ m := by
  refine ⟨⟨fun i=>derive hc (entire d.ea i) (c.h i) (c.h (i+1)),
    fun i=>derive hc (entire d.eb i) (c.g i) (c.g (i+1)),
    fun i x l=>lt_of_lt_of_le (iterate d.bp i 0) ((c.g i).low l)⟩,lad,?_⟩
  intro x j
  have l := le_of_lt j
  have w {a b : R} {u : Nat → R} (h : High.Sum u a) (g : High.Sum u b) : a=b :=
    le_antisymm (h.2 _ g.1) (g.2 _ h.1)
  have r : X₀ 0 x=d.A x := w (c.h 0 x l) (d.ra x l)
  have s : Y₀ 0 x=d.B x := w (c.g 0 x l) (d.rb x l)
  rw [r,s,d.ratio _ j,eq _ j]

theorem origin (c:Chart d X₀ Y₀) (i:Nat) :
    osc X₀ Y₀ i 0=(d.v (i+1)-d.v i)*Y₀ i 0 := by
  have e (j:Nat) : X₀ j 0=d.v j*Y₀ j 0 := by
    rw [(c.h j).zero (entire d.ea j),(c.g j).zero (entire d.eb j)]
    exact d.expanded j 0
  have h := lt_of_lt_of_le (iterate d.bp (i+1) 0) ((c.g (i+1)).low (r:=0) (le_refl _))
  rw [osc,e,e,Semiring.mul_assoc (d.v (i+1)),Field.mul_inv_cancel (by grind)]
  grind

theorem sign (c:Chart d X₀ Y₀) (i:Nat) (t:R) :
    0≤t*osc X₀ Y₀ i 0 ↔ 0≤t*d.inc i := by
  have h := lt_of_lt_of_le (iterate d.bp i 0) ((c.g i).low (r:=0) (le_refl _))
  have a (z:R) (p:0<z) : 0≤t*((d.v (i+1)-d.v i)*z) ↔ 0≤t*(d.v (i+1)-d.v i) := by
    rw [←Semiring.mul_assoc]
    exact (show 0*z≤t*(d.v (i+1)-d.v i)*z ↔ 0≤t*(d.v (i+1)-d.v i) from mul_le_mul_iff_of_pos_right p)
      |> fun w => by rw [Semiring.zero_mul] at w;exact w
  rw [c.origin,d.incEq,a _ h,a _ (mul_pos (d.nbp _) (d.nbp _))]

theorem tilted (c:Chart d X₀ Y₀) (i:Nat)
    (inc:∀ j,i≤j → 0<t*d.inc j) (hr:0<x) : 0<t*osc X₀ Y₀ i x := by
  have up (j:Nat) (h:i≤j) : t*d.v j<t*d.v (j+1) := by
    have z := inc j h
    rw [d.incEq,←Semiring.mul_assoc] at z
    have : 0<t*(d.v (j+1)-d.v j) :=
      (mul_lt_mul_iff_of_pos_right (mul_pos (d.nbp j) (d.nbp (j+1)))).mp
        (by rw [Semiring.zero_mul];exact z)
    grind
  have l := le_of_lt hr
  have ua := total (c.h i x l) ((entire d.ea i).pos l)
  have ya := total (c.g i x l) ((entire d.eb i).pos l)
  have du := scaled (entire d.ea i) hr (A:=X₀ (i+1)) (c.h (i+1))
  have dy := scaled (entire d.eb i) hr (A:=Y₀ (i+1)) (c.g (i+1))
  have bp (j:Nat) : 0<term (repeated (den d.q d.p) i) x j :=
    mul_pos (iterate d.bp _ _) (power_pos hr _)
  have co (j:Nat) : term (repeated d.a i) x j=d.v (i+j)*term (repeated (den d.q d.p) i) x j := by
    unfold term;rw [d.expanded];grind
  have yp := lt_of_lt_of_le (iterate d.bp (i+1) 0) ((c.g (i+1)).low l)
  exact tilt hr yp (signed (v:=fun j=>d.v (i+j)) bp co
    (fun j k h=>Variation.mono (a:=i+j) (b:=i+k) (fN:=fun j=>t*d.v j) up (by omega) (by omega))
    (up i (le_refl _)) ua ya du dy)

theorem stop (hc:CompleteUnit R) (c:Chart d X₀ Y₀) : ∃ k,Stops (osc X₀ Y₀) k := by
  obtain ⟨k,h⟩ := (d.noFour hc).stable
  refine ⟨k,?_⟩
  intro i l x xp t v
  by_cases e:x=0
  · rw [e];exact v
  have u : t*d.inc i<0 := by
    by_cases b:0≤t*d.inc i
    · have := (c.sign i t).mpr b;grind
    grind
  have w (j:Nat) (m:i≤j) : 0< -t*d.inc j := by
    rcases h with h|h
    · have a : t<0 := (mul_lt_mul_iff_of_pos_right (h i l)).mp
        (by rw [Semiring.zero_mul];exact u)
      exact mul_pos (by grind) (h j (by omega))
    have a : 0<t := (mul_lt_mul_iff_of_pos_right (show 0< -d.inc i by have := h i l;grind)).mp
      (by grind)
    have := mul_neg_of_pos_of_neg a (h j (by omega));grind
  have := c.tilted i w (show 0<x by grind)
  grind
end Chart
end ArmAbs

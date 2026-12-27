import VolDarboux
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol
variable {A : R → R}


/-- An approximate derivative with a monotone bounded error term.
The monotone part allows discontinuities in survival. -/
structure Envelope (F G S : R → R) (e C B : R) : Prop where
  order : ∀ x y,0≤x → x≤y → S y≤S x
  range : ∀ x,0≤x → 0≤S x ∧ S x≤1
  slope : 0≤C
  bound : 0≤B
  inc : ∀ x y,0≤x → x≤y →
    let E:=e+C*(y-x)+B*(S x-S y)
    (y-x)*(G x-E)≤F y-F x ∧ F y-F x≤(y-x)*(G x+E) ∧ G x-E≤G y

def EnvelopeAll (F G S : R → R) :=
  ∀ e,0<e → ∃ C B, Envelope F G S e C B

theorem Envelope.lower (q : Envelope F G S e C B) (a : 0≤x) (b : 0≤h) (w : C*h≤e)
    (k : ∀ u,x≤u → u≤x+h → t≤G u) :
    h*(t-2*e)≤F (x+h)-F x+h*B*(S x-S (x+h)) := by
  have j:=(q.inc x (x+h) a (by grind)).1
  have :=mul_le_mul_of_nonneg_left (k x (le_refl _) (by grind)) b
  have :=mul_le_mul_of_nonneg_left w b
  grind (ematch := 0)

theorem Envelope.probe (q : Envelope F G S e C B) (a : 0≤x) (b : 0≤h) (w : C*h≤e) :
    ∃ t, (∀ u,x≤u → u≤x+h → t≤G u) ∧
      F (x+h)-F x≤h*(t+4*e)+2*h*B*(S x-S (x+h)) := by
  refine ⟨G x-(2*e+B*(S x-S (x+h))),?_,?_⟩
  · intro u i j
    have l:=(q.inc x u a i).2.2
    have :=mul_le_mul_of_nonneg_left (q.order u _ (le_trans a i) j) q.bound
    have :=mul_le_mul_of_nonneg_left j q.slope
    grind (ematch := 0)
  have l:=(q.inc x (x+h) a (by grind)).2.1
  have :=mul_le_mul_of_nonneg_left w b
  grind (ematch := 0)

theorem Envelope.onMesh (q : Envelope F G S e C B) (a : 0≤x) (b : 0≤h) (w : C*h≤e)
    (k : ∀ u,x≤u → u≤x+(n:R)*h → t≤G u) :
    (n:R)*h*(t-2*e)≤F (x+(n:R)*h)-F x+h*B*(S x-S (x+(n:R)*h)) := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.zero_mul,Semiring.add_zero];grind
  | succ n ih =>
    rw [Semiring.natCast_succ,show x+((n:R)+1)*h=x+(n:R)*h+h by grind] at k ⊢
    have :=mul_nonneg (Moments.cast_nn n) b
    have i:=ih (fun u l r => k _ l (by grind))
    have j:=q.lower (show 0≤x+(n:R)*h by grind) b w (t:=t)
      (fun u l r => k _ (by grind) r)
    grind (ematch := 0)
#print axioms Envelope.onMesh

end Stopped

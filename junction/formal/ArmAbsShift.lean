import ArmAbsPlane
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

def Hold (x y:R) := -x≤y ∧ y≤x

theorem Hold.mul (h:Hold x y) (i:Hold u v) : Hold (x*u) (y*v) := by
  unfold Hold at *
  have := mul_nonneg (show 0≤x-y by grind) (show 0≤u-v by grind)
  have := mul_nonneg (show 0≤x+y by grind) (show 0≤u+v by grind)
  have := mul_nonneg (show 0≤x-y by grind) (show 0≤u+v by grind)
  have := mul_nonneg (show 0≤x+y by grind) (show 0≤u-v by grind)
  grind

theorem Hold.add (h:Hold x y) (i:Hold u v) : Hold (x+u) (y+v) := by unfold Hold at *;grind

theorem Hold.powers (h:Hold x y) (n:Nat) : Hold (x^n) (y^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero];unfold Hold;grind
  | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ];exact ih.mul h

theorem Hold.pulses (h:Hold x y) (n k:Nat) : Hold (pulse x k n) (pulse y k n) := by
  induction k generalizing n with
  | zero => rw [clean,clean];exact h.powers n
  | succ k ih =>
    cases n with
    | zero => rw [pulse,pulse,if_neg (by omega),if_neg (by omega)];unfold Hold;grind
    | succ n =>
      rw [step,step]
      exact Hold.mul (by unfold Hold;have := cast_pos (R:=R) n;grind) (ih n)

def Dom (x y:R) (l m:List R) := ∀ k i,Hold (walk l (pulse x k) i) (walk m (pulse y k) i)

theorem Dom.next {l m:List R} (d:Dom x y l m) (h:Hold (x-a) (y-b)) :
    Dom x y (a::l) (b::m) := by
  intro k i
  cases k with
  | zero => rw [walkZero,walkZero];exact h.mul (d _ _)
  | succ k =>
    rw [walkPos,walkPos]
    exact (h.mul (d _ _)).add (Hold.mul (by unfold Hold;have := cast_pos (R:=R) k;grind) (d _ _))

def cycle (p q:R) := [p,-p,q,-q,p,-p,q,-q]

theorem dominant (h:Hold q p) : Dom q p (cycle q p) (cycle p q) := by
  have a : Hold (q-q) (p-p) := by unfold Hold;grind
  have b : Hold (q- -q) (p- -p) := by unfold Hold at *;grind
  have c : Hold (q-p) (p-q) := by unfold Hold at *;grind
  have d : Hold (q- -p) (p- -q) := by unfold Hold at *;grind
  have z : Dom q p [] [] := fun k i => h.pulses i k
  exact (((((((z.next d).next c).next b).next a).next d).next c).next b).next a

def four (P Q:R) (F:Nat → R) := jump Q (jump P (jump Q (jump P F)))

theorem group (p:R) (F G:Nat → R) (h:∀ i,F (2*i)=G i) (i:Nat) :
    jump (-p) (jump p F) (2*i)=jump (p^2) G i := by
  unfold jump
  rw [h,show 2*i+1+1=2*(i+1) by omega,h];grind

theorem equation (p q:R) (F G:Nat → R) (h:∀ i,F (2*i)=G i) (i:Nat) :
    walk (cycle p q) F (2*i)=four (p^2) (q^2) G i :=
  group q _ _ (group p _ _ (group q _ _ (group p _ _ h))) i

theorem commute (P Q:R) (F:Nat → R) : four P Q F=four Q P F := by
  have k (G:Nat → R) : jump Q (jump P G)=jump P (jump Q G) := by
    funext i;unfold jump;grind
  unfold four;rw [k,k F]
end ArmAbs

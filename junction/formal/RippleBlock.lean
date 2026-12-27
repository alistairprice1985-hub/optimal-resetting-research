import BernVariance
import RippleFee
import RippleTransform

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

def span (R : Type) [Field R] (n : Nat) := ((n+2:Nat):R)

structure Block (E F w : R → R) (s C : R) (n : Nat) : Prop where
  bv : ∀ L, BV L w
  cap : ∀ x, -C≤w x ∧ w x≤C
  early : ∀ x, x≤s → w x=0
  late : ∀ x, span R n*s<x → w x=0
  transform : ∀ L z, span R n*s≤L → 0<z →
    lap E L z w=test E z s*(1-test E z s)*F (test E z s)

theorem span_le (h : m≤n) : span R m≤span R n := Bern.castLe (by omega)

theorem span_pos (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (n : Nat) : 0<span R n := cast_pos (n+1)

noncomputable def cell (s : R) (n : Nat) (x : R) :=
  stepAt (((n+1:Nat):R)*s) x-stepAt (((n+2:Nat):R)*s) x

theorem cellBV (s L : R) (n : Nat) : BV L (cell s n) :=
  subBV (stepBV L _) (stepBV L _)

private theorem gateRange (l : -C≤a) (h : a≤C) (j : s≤u) (k : u≤v) (x : R) :
    (-C≤a*(stepAt u x-stepAt v x) ∧ a*(stepAt u x-stepAt v x)≤C) ∧
    (x≤s → a*(stepAt u x-stepAt v x)=0) ∧ (v<x → a*(stepAt u x-stepAt v x)=0) := by
  unfold stepAt; split <;> split <;> grind

theorem atomBlock (hc : CompleteUnit R) (e₀ : Exponential E) (hs : 0<s) (n : Nat)
    (l : -C≤a) (h : a≤C) :
    Block E (fun t => a*t^n) (fun x => a*cell s n x) s C n := by
  have y := mul_nonneg (cast_nn (R:=R) n) (le_of_lt hs)
  have j : s≤((n+1:Nat):R)*s := by rw [Semiring.natCast_succ];grind
  have k : ((n+1:Nat):R)*s≤((n+2:Nat):R)*s := by rw [Semiring.natCast_succ];grind
  refine ⟨fun L => scaleBV _ (cellBV _ _ _),fun x => (gateRange l h j k x).1,
    fun x => (gateRange l h j k x).2.1,fun x => (gateRange l h j k x).2.2,?_⟩
  intro L z u p
  unfold span at u
  have i : Inside L (((n+1:Nat):R)*s) := ⟨by grind,by grind⟩
  have o : Inside L (((n+2:Nat):R)*s) := ⟨by grind,u⟩
  rw [lapScale hc e₀ p (by grind) (ofBV (cellBV s L n))]
  unfold cell
  rw [lapInterval hc e₀ p i o,testPow e₀,testPow e₀,
    Semiring.pow_succ _ (n+1),Semiring.pow_succ _ n]
  grind

theorem synth (hc : CompleteUnit R) (e₀ : Exponential E) (hs : 0<s) (p : Rep n C F) :
    ∃ w, Block E F w s C n := by
  induction p with
  | atom k a c l r => exact ⟨_,atomBlock hc e₀ hs k l r⟩
  | @sum n a b F G _ _ ih jh =>
    obtain ⟨w,u⟩ := ih
    obtain ⟨v,o⟩ := jh
    refine ⟨fun x => w x+v x,fun L => plusBV (u.bv _) (o.bv _),?_,?_,?_,?_⟩
    · intro x; have := u.cap x;have := o.cap x;grind
    · intro x h;rw [u.early x h,o.early x h];grind
    · intro x h;rw [u.late x h,o.late x h];grind
    intro L z h l
    have := mul_pos (span_pos R n) hs
    rw [lapAdd hc e₀ l (by grind) (ofBV (u.bv _)) (ofBV (o.bv _)),u.transform _ _ h l,o.transform _ _ h l]
    grind
  | more p i j ih =>
    obtain ⟨w,u⟩ := ih
    have l := mul_le_mul_of_nonneg_right (span_le (R:=R) i) (le_of_lt hs)
    exact ⟨w,u.bv,fun x => by have := u.cap x;grind,u.early,
      fun x h => u.late x (lt_of_le_of_lt l h),
      fun L z h => u.transform L z (le_trans l h)⟩

end Ripple


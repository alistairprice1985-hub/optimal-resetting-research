import ReflectCalc
import ArmAbsShift
import ShortSlope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

def bar (x:R) (i:Nat) := x^(2*i+1)*(((2*i+1:Nat):R))⁻¹

theorem dPower (i:Nat) : D (fun x:R=>x^(i+1)) (fun x=>((i+1:Nat):R)*x^i) := by
  induction i with
  | zero =>
    rw [show (fun x:R=>x^(0+1))=fun x=>x by funext;grind]
    apply D.id.eq
    intro x _
    rw [Semiring.natCast_succ,Semiring.natCast_zero];grind
  | succ i ih =>
    rw [show (fun x:R=>x^(i+1+1))=fun x=>x^(i+1)*x by funext;rw [Semiring.pow_succ]]
    apply (ih.mul D.id).eq
    intro x _
    rw [Semiring.natCast_succ (i+1),Semiring.pow_succ x i];grind

def Prim (P : R → Nat → R) (f:R → R) :=
  ∀ i:Nat, D (fun x=> P x i) (fun x=>x^(2*i)*f x)

theorem initial : Prim (bar (R:=R)) (fun _=>1) := by
  intro i
  apply ((dPower (2*i)).mul (D.const (((2*i+1:Nat):R))⁻¹)).eq
  intro x _
  have := Field.mul_inv_cancel (show ((2*i+1:Nat):R)≠0 by have := cast_pos (R:=R) (2*i);grind)
  grind

theorem Prim.next {U : R → Nat → R} (u : Prim U f) (a:R) :
    Prim (fun x=>jump a (U x)) (fun x=>f x*(x^2-a)) := by
  intro i
  apply ((u (i+1)).sub ((D.const a).mul (u i))).eq
  intro x _
  rw [show 2*(i+1)=2*i+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ]
  grind

theorem nondec (hc:CompleteUnit R) (d:D f g) (x₀:0≤x) (l:x≤y)
    (nn:∀ z,0≤z → 0≤g z) : f x≤f y := by
  obtain ⟨F,G,v,k⟩ := (D.const 0).sub d
  have a := v.decreases hc (show 0<x+1 by grind) (show x+1≤y+1 by grind) (by
    intro z b c
    have p := (k (z-1) (by grind)).2
    rw [show z-1+1=z by grind] at p
    have := nn (z-1) (by grind)
    grind)
  rw [(k x x₀).1,(k y (by grind)).1] at a
  grind

theorem primitive (hc:CompleteUnit R) (h:Hold q p) (P Q:R) (i:Nat) :
    Hold (four P Q (bar q) i) (four P Q (bar p) i) := by
  let f := fun x => four P Q (bar x) i
  have d : D f (fun x=>x^(2*i)*((x^2-P)*(x^2-Q))^2) := by
    apply ((((initial.next P).next Q).next P).next Q i).eq
    intros;grind
  have mono (x y:R) (a:0≤x) (b:x≤y) : f x≤f y := nondec hc d a b (by
    intro z _
    exact mul_nonneg (Reflect.evenPos _ _) sq_nonneg)
  have neg (x:R) : f (-x)= -f x := by
    have v (j:Nat) : bar (-x) j= -bar x j := by
      unfold bar
      rw [Semiring.pow_succ,Semiring.pow_succ x,Reflect.powEven];grind
    unfold f four
    simp only [jump,v];grind
  have hz : f 0=0 := by have := neg 0;rw [show -(0:R)=0 by grind] at this;grind
  change Hold (f q) (f p)
  unfold Hold at *
  by_cases e : 0≤p
  · have := mono 0 p (le_refl _) e;have := mono p q e (by grind);grind
  have := mono 0 (-p) (le_refl _) (by grind);have := mono (-p) q (by grind) (by grind)
  have := neg p;grind
end ArmAbs

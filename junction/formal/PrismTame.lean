import ArborCertified
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof Moments Witness
variable [Euclidean R] {f₁ f₂ g₁ g₂ h₁ : SeqR R}

structure Tame (f : SeqR R) (N : Nat) : Prop where
  value : 3≤4*f 0 ∧ f 0≤2
  tail : ∃ v : SeqR R,(∀ i,i<N → Abs (f (i+1)) (v i)) ∧
    ∀ i,i≤N → 0≤Moments.partialSum v i ∧ 4*Moments.partialSum v i≤1

theorem Tame.stable (h : Tame f₁ N) : Stable f₁ N := by
  obtain ⟨v,u,a⟩ := h.tail
  exact ⟨h.value.2,v,u,fun i j => ⟨(a i j).1,by have := h.value.1; have := (a i j).2; grind⟩⟩

theorem sumConstant (x : R) (n : Nat) :
    Moments.partialSum (fun _ => x) n=(n:R)*x := by
  induction n with
  | zero => rw [Moments.partialSum,Semiring.natCast_zero]; grind
  | succ n ih => rw [Moments.partialSum,Semiring.natCast_succ,ih]; grind

theorem tame (hc : CompleteUnit R) (hs : 0<s) (p : CloseOne s N f₁)
    (q : ∀ i,i≤N → Abs (f₂ i-f₁ i) x) (u : 16*((N+1:Nat):R)*x≤1) :
    Tame f₂ N := by
  obtain ⟨B,l,w⟩ := p
  obtain ⟨t,r,e,z,v⟩ := w.bound hc hs
  have a := q 0 (by omega)
  have b := v 0 (by omega)
  rw [Witness.offset,Semiring.pow_zero,Semiring.mul_one] at b
  have y := a.nn
  have m := mul_nonneg (Moments.cast_nn (R:=R) N) y
  rw [Semiring.natCast_succ] at u
  refine ⟨by unfold Abs at a b; constructor <;> grind,fun i => B*t^i+x,?_,?_⟩
  · intro i hi
    have d := v (i+1) hi
    rw [Witness.offset,Semiring.pow_succ] at d
    have := mul_le_mul_of_nonneg_left (show t≤1 by grind)
      (mul_nonneg z (High.pow_nn (le_of_lt r) i))
    exact ((d.up (show B*(t^i*t)≤B*t^i by grind)).add (q _ hi)).rewrite (by grind) rfl
  intro i hi
  have s (n : Nat) : Moments.partialSum (fun j => B*t^j+x) n=
      B*Moments.partialSum (fun j => t^j) n+(n:R)*x := by
    induction n with
    | zero => rw [Moments.partialSum,Moments.partialSum,Semiring.natCast_zero]; grind
    | succ n ih => simp only [Moments.partialSum,Semiring.natCast_succ,ih]; grind
  rw [s]
  obtain ⟨i₀,i₁⟩ := geom (le_of_lt r) (by grind) i
  have j : (i:R)≤(N:R) := by
    have h := Moments.cast_nn (R:=R) (N-i)
    have b := Semiring.natCast_add (α:=R) i (N-i)
    rw [show i+(N-i)=N by omega] at b; grind
  have := mul_le_mul_of_nonneg_right j y
  have := mul_nonneg (Moments.cast_nn (R:=R) i) y
  have := mul_nonneg z i₀
  have := mul_le_mul_of_nonneg_left i₁ z
  constructor <;> grind

theorem tameOne (hc : CompleteUnit R) (hs : 0<s) (p : CloseOne s N f₁) :
    Tame f₁ N := tame hc hs p (x:=0) (by intro i _; unfold Abs; grind) (by grind)

#print axioms tame

end Prism

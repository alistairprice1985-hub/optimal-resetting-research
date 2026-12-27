import TaperCoeff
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

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

/-- Finite coefficient energy for a real power series. -/
def mass (p : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => p 0 ^ 2 + mass (drop p) n

theorem massNN (p : Nat → R) (n : Nat) : 0≤mass p n := by
  induction n generalizing p with
  | zero => exact le_refl _
  | succ n ih =>
    rw [mass]
    have :=ih (drop p);have :=sq_nonneg (a:=p 0);grind

theorem massPoint (h : stop n p) (i : Nat) : p i ^ 2≤mass p n := by
  induction n generalizing p i with
  | zero => rw [h i (by omega),mass];grind
  | succ n ih =>
    rw [mass]
    cases i with
    | zero => have :=massNN (drop p) n;grind
    | succ i =>
      have u:=ih (p:=drop p) (fun _ j => h _ (Nat.succ_le_succ j)) i
      have :=sq_nonneg (a:=p 0)
      change (drop p i)^2≤_
      grind

theorem filterStep (n : Nat) (p : Nat → R) (a x : R) :
    ∃ q : Nat → R, ∃ t,stop n q ∧
      mass q n+(1-a^2)*t^2=mass p n+(1-a^2)*x^2 ∧
      ∀ y,(1-a*y)*read q n y=(y-a)*read p n y+(1-a^2)*(x-y^n*t) := by
  induction n generalizing p x with
  | zero =>
    refine ⟨fun _ => 0,x,fun _ _ => rfl,rfl,?_⟩
    intro y;rw [readZero,readZero,Semiring.pow_zero];grind
  | succ n ih =>
    let w:=p 0+a*x
    obtain ⟨q,t,u,v,e⟩:=ih (drop p) w
    refine ⟨put (x-a*w) q,t,?_,?_,?_⟩
    · intro i l
      cases i with
      | zero => omega
      | succ i => exact u i (by omega)
    · rw [mass,mass,put,show drop (put (x-a*w) q)=q from rfl]
      have h : (x-a*w)^2+(1-a^2)*w^2=(p 0)^2+(1-a^2)*x^2 := by unfold w;grind
      grind (ematch := 0)
    intro y
    have e₁:=e y
    rw [readStep,readStep,put,show drop (put (x-a*w) q)=q from rfl,Semiring.pow_succ]
    have h : (1-a*y)*(x-a*w)+y*((y-a)*read (drop p) n y+(1-a^2)*(w-y^n*t))=
        (y-a)*(p 0+y*read (drop p) n y)+(1-a^2)*(x-y^n*y*t) := by unfold w;grind
    rw [←e₁] at h
    grind (ematch := 0)

#print axioms filterStep
end Fine

end Optical.Taper

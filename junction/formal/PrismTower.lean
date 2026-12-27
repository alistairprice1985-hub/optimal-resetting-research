import PrismCalc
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

open Bridge Witness Moments
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

def Tower (F : R → R) :=
  ∃ M : Table R, (∀ x,0<x → M 0 x=F x) ∧ ∀ n,Ladder M n

theorem Tower.series (hc : CompleteUnit R) (p : Short.Taylor.Entire α₀)
    (q : Represents α₀ F) : Tower F := by
  classical
  let E := {g : R → R // ∃ (a : Nat → R) (c : R) (f : R → R),
    Short.Taylor.Entire a ∧ Represents a f ∧ ∀ x,0<x → g x=c*f x}
  have j : ∀ i : Nat, ∀ g : E, ∃ h : E, Der g.val (fun x => -((i+1:Nat):R)*h.val x) := by
    intro i g
    obtain ⟨a,c,f,u,v,w⟩ := g.property
    obtain ⟨l,d⟩ := u.derived.represent hc
    let b := -(((i+1:Nat):R))⁻¹*c
    refine ⟨⟨fun x => b*l x,_,_,_,u.derived,d,fun _ _ => rfl⟩,
      derOf ((Der.const c).mul (der (Short.Taylor.derive hc u v d))) w ?_⟩
    intro x _
    dsimp [b]
    have h := cast_pos (R:=R) i
    have := congrArg (fun z => c*l x*z) (Field.mul_inv_cancel (show ((i+1:Nat):R)≠0 by grind))
    grind
  let start : E := ⟨F,α₀,1,F,p,q,by intro x _; grind⟩
  let M : Nat → E := Nat.rec (motive:=fun _ => E) start (fun n g => Classical.choose (j n g))
  exact ⟨fun n => (M n).val,fun _ _ => rfl,fun _ i _ => Classical.choose_spec (j i (M i))⟩

theorem Tower.add (p : Tower F) (q : Tower G) : Tower (fun t => F t+G t) := by
  obtain ⟨f,j,a⟩ := p
  obtain ⟨g,k,b⟩ := q
  refine ⟨fun n t => f n t+g n t,fun t ht => by dsimp only; rw [j t ht,k t ht],?_⟩
  intro n i hi
  apply ((a n i hi).add (b n i hi)).eq
  intro x; grind

theorem Tower.mul (p : Tower F) (q : Tower G) : Tower (fun t => F t*G t) := by
  obtain ⟨f,j,a⟩ := p
  obtain ⟨g,k,b⟩ := q
  exact ⟨_,fun t ht => (convZero f g t).trans (by rw [j t ht,k t ht]),fun n => multiply (a n) (b n)⟩

theorem Tower.arg [Euclidean R] (p : Tower F) (hk : 1≤K) : Tower (fun t => F (K⁻¹*t)) := by
  obtain ⟨f,j,a⟩ := p
  exact ⟨_,fun t ht => show Witness.segment K f 0 t=_ by
    rw [Witness.segment,resize,Semiring.pow_zero,j _ (mul_pos (inverseScale hk).1 ht)]; grind,
    fun n => segmentLadder hk (a n)⟩

theorem Tower.basic (p : Generated m F) (a : ∀ n,Ladder m n) : Tower F := by
  obtain ⟨M,h,j⟩ := p.ladder a
  exact ⟨M,fun t _ => by rw [h],j⟩

theorem Tower.empty (p : Generated (fun _ _ => (0:R)) F) : Tower F :=
  basic p (fun _ _ _ => (Der.const 0).eq (by intro; grind))

theorem Tower.const (a : R) : Tower (fun _ => a) := empty (.const a)
theorem Tower.variableR : Tower (id : R → R) := empty .ident

#print axioms Tower.series

end Prism

import ArborInverse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Moments
variable {G₀ : Nat → R → R}

inductive Generated (M : Nat → R → R) : (R → R) → Prop
| ident : Generated M id
| const (a : R) : Generated M (fun _ => a)
| term (n : Nat) : Generated M (M n)
| add {u v} : Generated M u → Generated M v → Generated M (fun x => u x+v x)
| sub {u v} : Generated M u → Generated M v → Generated M (fun x => u x-v x)
| mul {u v} : Generated M u → Generated M v → Generated M (fun x => u x*v x)
| inv {u} : Generated M u → (∀ x, 0<x → 0<u x) → Generated M (fun x => (u x)⁻¹)

theorem Generated.step (q : Generated G₀ F) (a : ∀ n, Ladder G₀ n) :
    ∃ g, Der F g ∧ Generated G₀ g := by
  induction q with
  | ident => exact ⟨_,Der.id,.const 1⟩
  | const b => exact ⟨_,Der.const b,.const 0⟩
  | term i => exact ⟨_,a (i+1) i (by omega),.mul (.const _) (.term _)⟩
  | add _ _ j k =>
    obtain ⟨_,s,p⟩ := j
    obtain ⟨_,t,r⟩ := k
    exact ⟨_,s.add t,.add p r⟩
  | sub _ _ j k =>
    obtain ⟨_,s,p⟩ := j
    obtain ⟨_,t,r⟩ := k
    exact ⟨_,s.sub t,.sub p r⟩
  | mul u v j k =>
    obtain ⟨_,s,p⟩ := j
    obtain ⟨_,t,r⟩ := k
    exact ⟨_,s.mul t,.add (.mul p v) (.mul u r)⟩
  | inv u v j =>
    obtain ⟨g,s,p⟩ := j
    have w := u.inv v
    have neg : Generated G₀ (fun x => -g x) := by
      rw [show (fun x => -g x)=(fun x => 0-g x) by funext; grind]
      exact .sub (.const 0) p
    exact ⟨_,reciprocal s v,.mul (.mul neg w) w⟩

theorem Generated.ladder (q : Generated G₀ F) (a : ∀ n, Ladder G₀ n) :
    ∃ M : Nat → R → R, M 0=F ∧ ∀ n, Ladder M n := by
  classical
  let E := {g : R → R // Generated G₀ g}
  have j : ∀ i : Nat, ∀ g : E, ∃ h : E, Der g.val (fun x => -((i+1:Nat):R)*h.val x) := by
    intro i g
    obtain ⟨u,t,v⟩ := g.property.step a
    refine ⟨⟨_,Generated.mul (.const (-(((i+1:Nat):R))⁻¹)) v⟩,t.eq ?_⟩
    intro x
    have l := cast_pos (R:=R) i
    have := congrArg (fun z => u x*z) (Field.mul_inv_cancel (show ((i+1:Nat):R)≠0 by grind))
    grind
  let M : Nat → E := Nat.rec (motive:=fun _ => E) ⟨F,q⟩ (fun n g => Classical.choose (j n g))
  exact ⟨fun n => (M n).val,rfl,fun _ i _ => Classical.choose_spec (j i (M i))⟩

#print axioms Generated.ladder

end Arbor

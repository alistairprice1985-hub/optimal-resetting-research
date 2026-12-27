import CorrectRace
import CorrectExtract
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
open Short.Vol Gate
namespace Race
variable (j : Race u) (w : ∀ i, Stripe (u i)) {V F J : R}
def limitCost (V J Z : R) := low j.B V J - peak j.H j.D j.g Z V
theorem sample (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) F) (rp : ∀ i, 0<r i) (small : ∀ i, r i≤384)
    (rz : ∀ i, r i=(u i).e*z i) (neg : Late (fun i => j.cost w i (r i)<0))
    (choice : F=0 ∨ ∃ δ : R, 0<δ ∧ Late (fun i => δ≤z i)) :
    ∃ (J Z : R) (σ : Nat → Nat), Cofinal σ ∧ 0≤J ∧ 0≤Z ∧ J^2*Z=0 ∧
      Lim (fun i => z (σ i)) Z ∧
      Lim (fun i => j.cost w (σ i) (r (σ i))) (j.limitCost V J Z) := by
  have zp (i : Nat) : 0<z i := (mul_lt_mul_iff_of_pos_left (u i).ep).mp
    (by rw [←rz i,Semiring.mul_zero];exact rp i)
  obtain ⟨x,xp,eq⟩ := scaling (u:=u) zp
  have y (i : Nat) : (x i)^2*r i=(u i).e^2 := by
    rw [rz i,show (x i)^2*((u i).e*z i)=(u i).e*((x i)^2*z i) by grind,eq];grind
  obtain ⟨c,p,cp,l,e⟩ := j.s.admissible j.f w j.hp xp rp y rz small
  obtain ⟨X,Z,σ,k,t,h,o,q⟩ := Energy.extract (u 0).seg.complete cp j.bp
    (fun i => (u i).ep) xp zp j.s.el (v.inv vp) l d e neg choice
  have m := Stripe.profile j.f.part (j.s.pick k) (fun i => w (σ i)) (v.pick k) vp
    (d.pick k) (fun i => xp (σ i)) t (fun i => rp (σ i)) (fun i => y (σ i))
    (fun i => rz (σ i)) h q
  exact ⟨X,Z,σ,k,t.nn (fun i => le_of_lt (xp _)),h.nn (fun i => le_of_lt (zp _)),o,h,
    m.congr (fun _ => rfl) (by unfold limitCost low peak B D g;grind)⟩

theorem favored (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) F) (sp : j.D*V<j.H) (m : ∀ i, Winner (j.cost w i) (r i)) :
    Late (fun i => j.cost w i (r i)<0) := by
  obtain ⟨_,z,_,p,_,l⟩ := targets vp j.bp j.gp sp
  have h : -peak j.H j.D j.g z V<0 := by
    have a := mul_pos j.gp (mul_pos p p)
    unfold peak;rw [←l];grind
  exact ((j.highTest w v vp d p).up h).imp (fun i y =>
    lt_of_le_of_lt ((m i).2 _ (le_of_lt (mul_pos (u i).ep p))) y)
#print axioms favored
#print axioms sample
end Race
end Tip
end Correct

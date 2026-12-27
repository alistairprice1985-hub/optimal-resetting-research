import CorrectSampled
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
def outcome (V F Z E : R) : Prop :=
    (Z=0 ∧ (F=0 → score j.H j.D j.B 4 V≤4*j.g)) ∨
    (2*j.g*Z=j.H-j.D*V ∧ 4*j.g*E+(j.H-j.D*V)^2=0 ∧
      (F=0 → 4*j.g≤score j.H j.D j.B 4 V))

theorem compare {E : R} (vp : 0<V) (e : J^2*Z=0)
    (p : E=j.limitCost V J Z) (high : 4*j.g*E+(j.H-j.D*V)^2≤0)
    (l : F=0 → 4*V^2*j.B*E+1≤0) : j.outcome V F Z E := by
  have i := j.gp
  have b := j.bp
  have k : 0<4*V^2*j.B := by have := mul_pos (mul_pos vp vp) b;grind
  by_cases q : Z=0
  · refine Or.inl ⟨q,fun _ => ?_⟩
    have y : E=low j.B V J := by rw [p,q];unfold limitCost peak;grind
    have t : 0≤4*V^2*j.B*E+1 := by rw [y,lowId vp];exact sq_nonneg
    have := mul_le_mul_of_nonneg_left t (show 0≤4*j.g by grind)
    have := mul_le_mul_of_nonneg_left high (le_of_lt k)
    unfold score
    grind
  have u : J=0 := by
    have t : J^2=0 := by
      have s := Field.mul_inv_cancel q
      rw [show J^2=J^2*(Z*Z⁻¹) by rw [s,Semiring.mul_one],←Semiring.mul_assoc,e]
      grind
    have := sq_nonneg (a:=J)
    by_cases h : J=0
    · assumption
    have := Field.inv_mul_cancel h
    have r : J⁻¹*(J*J)=0 := by rw [show J*J=0 by grind];grind
    rw [←Semiring.mul_assoc,this] at r;grind
  have y : E= -peak j.H j.D j.g Z V := by rw [p,u];unfold limitCost low;grind
  have t := highId j.H j.D j.g V Z
  rw [←y] at t
  have s := sq_nonneg (a:=2*j.g*Z-(j.H-j.D*V))
  have small {x : R} (a : x^2≤0) : x=0 := by
    by_cases k : x<0
    · have := mul_pos_of_neg_of_neg k k;grind
    by_cases l : 0<x
    · have := mul_pos l l;grind
    grind
  have r : 2*j.g*Z=j.H-j.D*V := by
    have := small (show (2*j.g*Z-(j.H-j.D*V))^2≤0 from t ▸ high)
    grind
  have h : 4*j.g*E+(j.H-j.D*V)^2=0 := by grind
  refine Or.inr ⟨r,h,fun q => ?_⟩
  have := mul_le_mul_of_nonneg_left (l q) (show 0≤4*j.g by grind)
  have l := congrArg (fun x => 4*V^2*j.B*x) h
  dsimp only at l
  unfold score
  grind

theorem classify (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) F) (sp : j.D*V<j.H) (m : ∀ i, Winner (j.cost w i) (r i))
    (rp : ∀ i, 0<r i) (small : ∀ i, r i≤384)
    (rz : ∀ i, r i=(u i).e*z i)
    (choice : F=0 ∨ ∃ δ : R, 0<δ ∧ Late (fun i => δ≤z i)) :
    ∃ (Z E : R) (σ : Nat → Nat), Cofinal σ ∧ Lim (fun i => z (σ i)) Z ∧
      Lim (fun i => j.cost w (σ i) (r (σ i))) E ∧ j.outcome V F Z E := by
  obtain ⟨J,Z,σ,h,_,_,l,t,c⟩ := j.sample w v vp d rp small rz (j.favored w v vp d sp m) choice
  obtain ⟨x,y,xp,yp,k,e⟩ := targets vp j.bp j.gp sp
  refine ⟨Z,_,σ,h,t,c,j.compare vp l rfl ?_ ?_⟩
  · have r := c.le ((j.highTest w v vp d yp).pick h) (Late.all fun i =>
      (m _).2 _ (le_of_lt (mul_pos (u (σ i)).ep yp)))
    have q := highId j.H j.D j.g V y
    rw [e] at q
    have := mul_le_mul_of_nonneg_left r (show 0≤4*j.g by have := j.gp;grind)
    grind
  intro f
  rw [f] at d
  obtain ⟨a,p,w0⟩ := j.lowTest w v vp d xp
  have r := c.le (w0.pick h) (Late.all fun i => (m _).2 _ (le_of_lt (p (σ i))))
  have q := lowId vp x j.B
  rw [k] at q
  have := mul_le_mul_of_nonneg_left r (show 0≤4*V^2*j.B by have := mul_pos (mul_pos vp vp) j.bp;grind)
  grind
#print axioms classify
end Race
end Tip
end Correct

import CorrectRace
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
theorem diagonal {P : Nat → R → Prop} (bad : ¬ Late (fun i => ∀ y, ¬P i y)) :
    ∃ (σ : Nat → Nat) (r : Nat → R), Cofinal σ ∧ ∀ i, P (σ i) (r i) := by
  have p (n : Nat) : ∃ j, n≤j ∧ ∃ r, P j r := by
    apply Classical.byContradiction
    intro d
    exact bad ⟨n,fun j h r k => d ⟨j,h,r,k⟩⟩
  let σ := fun i => Classical.choose (p i)
  have spec (i : Nat) : i≤σ i ∧ ∃ r, P (σ i) r := Classical.choose_spec (p i)
  exact ⟨σ,fun i => Classical.choose (spec i).2,fun i => (spec i).1,
    fun i => Classical.choose_spec (spec i).2⟩

theorem step {e : Nat → R} (ep : ∀ i, 0<e i) (r : Nat → R) :
    ∃ z : Nat → R, ∀ i, r i=e i*z i :=
  ⟨fun i => (e i)⁻¹*r i,fun i => by rw [←Semiring.mul_assoc,Field.mul_inv_cancel
    (by have := ep i;grind),Semiring.one_mul]⟩
variable {L : R}
def Full (w : ∀ i, Stripe (u i)) (L : R) :=
  ∀ i, (w i).L=L ∧ (w i).v*(u i).e+(w i).t=L

theorem depth (l : 0<L) (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (full : Full w L) (s : Lim (fun i => (u i).e) 0) :
    Lim (fun i => (w i).d) 0 := by
  have t : Lim (fun i => (w i).t) L := ((Lim.const L).sub (v.mul s)).congr
    (fun i => by have := (full i).2;grind) (by grind)
  exact (v.mul t).ratio s.cube (mul_pos vp l)
    (Late.all fun i => by have := (w i).dy;grind) (by grind)

theorem weight (_l : 0<L) (v : Lim (fun i => (w i).v) V) (full : Full w L)
    (s : Lim (fun i => (u i).e) 0) :
    Lim (fun i => (u i).e^8*(w i).n.model.mass) L := by
  have t : Lim (fun i => (w i).t) L := ((Lim.const L).sub (v.mul s)).congr
    (fun i => by have := (full i).2;grind) (by grind)
  apply (((s.pow 8).mul (Lim.const L)).add (((Lim.const 1).sub (s.pow 8)).mul t)).congr
  · intro i
    have y := (w i).vp
    have p := mul_pos y (u i).ep
    obtain ⟨m,_⟩ := Cell.longForm (w i).n (le_of_lt p) (le_of_lt (w i).tp) (w i).fits
    rw [m,(full i).1]
    have j := congrArg (fun x => x*(w i).t) (u i).ke
    dsimp only at j
    grind
  grind

theorem excludeZero (l : 0<L) (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (full : Full w L) : Late (fun i => 0<j.cost w i 0) := by
  obtain ⟨B,h,e⟩ := j.s.scaledLoad j.b j.c j.k
  have s := ((v.mul h).mul (weight w l v full j.s.el)).sub j.s.el.cube
  have p : 0<V*j.B*L-(0:R)^3 := by have := mul_pos (mul_pos vp j.bp) l;grind
  apply (s.low p).imp
  intro i z
  have t := (w i).initial j.f.part
  rw [e i] at t
  have r := congrArg (fun x => (u i).e^3*x) t
  dsimp only at r
  apply (mul_lt_mul_iff_of_pos_left (show 0<(u i).e^5 by
    have b := mul_pos (u i).ep (u i).ep
    have := mul_pos (mul_pos b b) (u i).ep;grind)).mp
  unfold cost;grind
#print axioms excludeZero
end Race
end Tip
end Correct

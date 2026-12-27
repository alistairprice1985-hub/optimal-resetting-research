import CorrectFull
import CorrectClassify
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
structure Bracket {u : Nat → Tip R} (j : Race u) (a b δ : R) : Prop where
  ap : 0<a
  ab : a<b
  dp : 0<δ
  gap : 2*j.g*δ<j.H-j.D*b
  l : score j.H j.D j.B 4 a<4*j.g
  h : 4*j.g<score j.H j.D j.B 4 b

variable {a b δ L : R}
theorem bracket (q : 16*j.D^2*j.g<j.B*j.H^4) : ∃ a b δ, Bracket j a b δ := by
  obtain ⟨a,b,p,l,h,_,x,y⟩ := brackets (k:=4) (B:=j.B) j.hp j.dp j.gp (by grind)
  obtain ⟨δ,t⟩ := divide (show 0<4*j.g by have := j.gp;grind) (j.H-j.D*b)
  have d : 0<δ := (mul_lt_mul_iff_of_pos_left (show 0<4*j.g by have := j.gp;grind)).mp
    (by grind)
  exact ⟨a,b,δ,p,l,d,by grind,x,y⟩

def CorrectSide (a b δ e v r : R) := 0<r ∧
  ((r<e*δ ∧ v≠b) ∨ (e*δ<r ∧ v≠a))

theorem side (k : Bracket j a b δ) (l : 0<L) (full : Full w L)
    (v : Lim (fun i => (w i).v) V) (vp : a≤V) (vb : V≤b)
    (m : ∀ i, Winner (j.cost w i) (r i)) (small : ∀ i, r i≤384) :
    ∃ i, CorrectSide a b δ (u i).e (w i).v (r i) := by
  have p := lt_of_lt_of_le k.ap vp
  have d := depth w l v p full j.s.el
  have gain : 2*j.g*δ<j.H-j.D*V := by
    have := mul_le_mul_of_nonneg_left vb (le_of_lt j.dp)
    have := k.gap
    grind
  have s : j.D*V<j.H := by have := mul_pos j.gp k.dp;grind
  obtain ⟨n,q⟩ := (j.favored w v p d s m).and (j.excludeZero w l v p full)
  let σ := fun i => i+n
  have h : Cofinal σ := fun i => by unfold σ;omega
  have rp (i : Nat) : 0<r (σ i) := by
    have := q (σ i) (by unfold σ;omega)
    have := (m (σ i)).1
    grind
  obtain ⟨z,rz⟩ := step (fun i => (u (σ i)).ep) (fun i => r (σ i))
  obtain ⟨Z,E,τ,t,yl,_,o⟩ := (j.pick h).classify (fun i => w (σ i)) (v.pick h) p
    (d.pick h) s (fun i => m (σ i)) rp (fun i => small (σ i)) rz (Or.inl rfl)
  change j.outcome V 0 Z E at o
  have vl := v.pick (h.comp t)
  rcases o with ⟨z0,c⟩|⟨e,_,c⟩
  · have a0 : V<b := by have := c rfl;have := k.h;grind
    obtain ⟨i,x,y⟩ := ((yl.up (show Z<δ by rw [z0];exact k.dp)).and (vl.up a0)).one
    refine ⟨σ (τ i),rp _,Or.inl ⟨?_,by grind⟩⟩
    rw [rz (τ i)]
    exact (mul_lt_mul_iff_of_pos_left (u _).ep).mpr x
  have a0 : a<V := by have := c rfl;have := k.l;grind
  have z0 : δ<Z := (mul_lt_mul_iff_of_pos_left (show 0<2*j.g by have := j.gp;grind)).mp
    (by rw [e];exact gain)
  obtain ⟨i,x,y⟩ := ((yl.low z0).and (vl.low a0)).one
  refine ⟨σ (τ i),rp _,Or.inr ⟨?_,by grind⟩⟩
  rw [rz (τ i)]
  exact (mul_lt_mul_iff_of_pos_left (u _).ep).mpr x
#print axioms side
end Race
end Tip
end Correct

import CorrectRange
import CorrectProtection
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
variable {a b δ L : R} {N : Nat → R}
def EndSide (a b d n r : R) := (r=0 ∧ n≠a) ∨ (d<r ∧ n≠b)
theorem thinSide (k : Range j V a b δ) (t : Thin j w V L N) (nl : Lim N J)
    (lo : a≤J) (m : ∀ i, Winner (j.cost w i) (r i)) (small : ∀ i, r i≤384) :
    ∃ i, EndSide a b ((u i).e*δ) (N i) (r i) := by
  have v : Lim (fun i => (w i).v) V := (Lim.const V).congr (fun i => (t.speed i).symm) rfl
  have d := j.inverseWidth w t nl
  obtain ⟨_,z,_,zp,_,e⟩ := targets k.vp j.bp j.gp k.gap
  have p : -peak j.H j.D j.g z V< -a := by
    have x := highId j.H j.D j.g V z
    rw [e,show j.H-j.D*V-(j.H-j.D*V)=0 by grind] at x
    have := k.l
    apply (mul_lt_mul_iff_of_pos_left (show 0<4*j.g by have := j.gp;grind)).mp
    grind
  have h := (j.highTest w v k.vp d zp).up p
  obtain ⟨n,g⟩ := h.and (j.protectedWindow w t nl (Range.permits j k lo))
  apply Classical.byContradiction
  intro no
  let σ := fun i => i+n
  have l : Cofinal σ := fun i => by unfold σ;omega
  have yes (i : Nat) : (u (σ i)).e*δ<r (σ i) ∧ N (σ i)=b := by
    let o := σ i
    have bad : ¬EndSide a b ((u o).e*δ) (N o) (r o) := fun j => no ⟨o,j⟩
    obtain ⟨x,y⟩ := g o (by unfold o σ;omega)
    have p := m o
    have f := p.2 _ (le_of_lt (mul_pos (u o).ep zp))
    have z0 : 0<r o := by
      have := p.1
      have := t.height o
      unfold EndSide at bad
      grind
    have j : (u o).e*δ<r o := by
      by_cases h : r o≤(u o).e*δ
      · exact False.elim (y _ z0 h p)
      grind
    exact ⟨j,by unfold EndSide at bad;unfold o at *;grind⟩
  obtain ⟨y,eq⟩ := step (fun i => (u (σ i)).ep) (fun i => r (σ i))
  have rp (i : Nat) := lt_trans (mul_pos (u (σ i)).ep k.dp) (yes i).1
  have u0 (i : Nat) : δ≤y i := YLow.cancel (u (σ i)).ep
    (by have := eq i;have := (yes i).1;grind)
  obtain ⟨Z,E,τ,q,yl,c,o⟩ := (j.pick l).classify (fun i => w (σ i))
    (v.pick l) k.vp (d.pick l) k.gap (fun i => m (σ i)) rp (fun i => small (σ i))
    eq (Or.inr ⟨δ,k.dp,Late.all u0⟩)
  have z0 := (Lim.const δ).le yl (Late.all fun i => u0 (τ i))
  change j.outcome V j.B Z E at o
  have bound (i : Nat) : j.cost w (σ i) (r (σ i))≤ -b := by
    have x := (m (σ i)).2 0 (le_refl _)
    rw [t.height,(yes i).2] at x
    exact x
  have a0 := c.le (Lim.const (-b)) (Late.all fun i => bound (τ i))
  have := mul_le_mul_of_nonneg_left a0 (show 0≤4*j.g by have := j.gp;grind)
  have := k.h
  have := k.dp
  unfold outcome at o
  grind
#print axioms thinSide
end Race
end Tip
end Correct

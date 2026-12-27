import CorrectMove
import CorrectLane
import CorrectCost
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
namespace Stripe
variable {t : Tip R} (a : Stripe t)
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R}
variable (f : PathParts b c k P S Y U W A)
open Short.Vol Gate
omit a in
theorem common {L M r j α β γ δ K : R}
    {p : Segment (layer α β K) L K} {q : Segment (layer γ δ K) M K}
    (m : Solver p) (n : Solver q) (s : L=M) (h : 0≤r) (hk : 1≤K)
    (ha : Inside L α) (hb : Inside L β) (hu : Inside M γ) (hv : Inside M δ)
    (i : -j≤γ-α ∧ γ-α≤j) (l : -j≤δ-β ∧ δ-β≤j) :
    -((2*(K-1))*j)≤n.model.rho r-m.model.rho r ∧
      n.model.rho r-m.model.rho r≤(2*(K-1))*j := by
  subst M
  exact Barrier.move m n h hk ha hb hu hv i l

structure Motion (w : R → Stripe t) (D : R) : Prop where
  dp : 0<D
  kp : 1<t.K
  length : ∀ y z, Inside 1 y → Inside 1 z → (w y).L=(w z).L
  vary : ∀ y z, Inside 1 y → Inside 1 z → y≤z →
    (-(D*(z-y))≤(w z).v*t.e-(w y).v*t.e ∧ (w z).v*t.e-(w y).v*t.e≤D*(z-y)) ∧
    (-(D*(z-y))≤((w z).v*t.e+(w z).t)-((w y).v*t.e+(w y).t) ∧
      ((w z).v*t.e+(w z).t)-((w y).v*t.e+(w y).t)≤D*(z-y))

theorem lane {w : R → Stripe t} {D : R} (m : Motion w D) (p : Lens b c P S Y U W A k) :
    ∃ C, Contest (contestRaw w P S Y U) C 384 := by
  have kp : 0<t.K-1 := by have := m.kp;grind
  apply contest p w (C:=2*(t.K-1)*D) (mul_pos (by grind) m.dp)
  intro y z i l h r j
  have e (a : Stripe t) : Inside a.L (a.v*t.e) ∧ Inside a.L (a.v*t.e+a.t) := by
    have := mul_pos a.vp t.ep
    have := a.tp
    have := a.fits
    unfold Inside;grind
  obtain ⟨u,v⟩ := m.vary y z i l h
  have x := common (w y).n (w z).n (m.length y z i l) j.1 (le_of_lt m.kp)
    (e (w y)).1 (e (w y)).2 (e (w z)).1 (e (w z)).2 u v
  rwa [←Semiring.mul_assoc (2*(t.K-1)) D] at x

include f
theorem winner {x : R} :
    Winner (a.cost b c P S Y U) x ↔ Winner (raw P S Y U t.m.model.X a.n.model.X) x := by
  have e := mul_pos a.vp t.ep
  have j : 0<t.e^2 := by have := mul_pos t.ep t.ep;grind
  have p := Raw.loadPos f t.m
  have q (r : R) : a.cost b c P S Y U x≤a.cost b c P S Y U r ↔
      raw P S Y U t.m.model.X a.n.model.X x≤raw P S Y U t.m.model.X a.n.model.X r := by
    unfold cost
    rw [mul_le_mul_iff_of_pos_left (inv_pos_iff.mpr j)]
    have l := mul_le_mul_iff_of_pos_left (a:=Raw.load b c t.m*
      raw P S Y U t.m.model.X a.n.model.X x-(Raw.load b c t.m*(P 0).v+Raw.unit b c*(S 0).v))
      (b:=Raw.load b c t.m*raw P S Y U t.m.model.X a.n.model.X r-
        (Raw.load b c t.m*(P 0).v+Raw.unit b c*(S 0).v)) e
    have h := mul_le_mul_iff_of_pos_left (a:=raw P S Y U t.m.model.X a.n.model.X x)
      (b:=raw P S Y U t.m.model.X a.n.model.X r) p
    grind
  exact ⟨fun h => ⟨h.1,fun r l => (q r).mp (h.2 r l)⟩,
    fun h => ⟨h.1,fun r l => (q r).mpr (h.2 r l)⟩⟩
#print axioms lane
#print axioms winner
end Stripe
end Tip
end Correct

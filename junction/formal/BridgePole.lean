import BridgeArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R]
variable {u : Arm R} {z' : C R}

def single (u : Arm R) (d : R) (z : C R) (i : Nat) :=
  (real (u.μ i)+z)*real ((u.μ i+d)⁻¹)
def clear (u : Arm R) (d : R) (n : Nat) (z : C R) := product (single u d z) n
def dist (u : Arm R) (z : C R) := fun i => mag (real (u.μ i)+z)
def parts (u : Arm R) (d : R) (z : C R) := fun i => mag (single u d z i)

theorem magClear (u : Arm R) (d : R) (n : Nat) (z : C R) :
    mag (clear u d n z) = Count.prod (parts u d z) n := magProduct _ _

theorem Modes.norm (h : Modes r u) (p : 0 < d) (z : C R) :
    High.Normalized u.μ (dist u z) (parts u d z) d := by
  intro i
  have m := h.spectral.pole i
  have l : 0 < u.μ i+d := by grind
  refine ⟨magNN _,?_⟩
  unfold parts dist single
  rw [magMul,magReal (by have := inv_pos_iff.mpr l; grind),Semiring.mul_assoc,
    Field.inv_mul_cancel (by grind),Semiring.mul_one]

theorem Modes.radial (h : Modes r u) (s : mag z' ≤ 90*d) :
    ∀ i, u.μ i-90*d ≤ dist u z' i ∧ dist u z' i ≤ u.μ i+90*d := by
  intro i
  have p := h.spectral.pole i
  have := magShift (show 0 ≤ u.μ i by grind) z'
  unfold dist; grind

theorem Modes.qbound (h : Modes r u) (p : 0 < d) (s : mag z' ≤ 90*d) (n : Nat) :
    mag (clear u d n z') ≤ 90^n := by
  rw [magClear]
  exact (High.upperQ (fun i => High.upperFactor (h.spectral.pole i) p
     (h.norm p z' i) (h.radial s i).2) n).2

/-- Remove a single normalized factor before applying absolute values.
    The identity below uses no estimate on the distance to a low pole. -/
theorem cancel {g f : Nat → R} (hdr : High.Normalized u.μ g f d)
    (h : a*g k = b) (lt : k < n) :
    Count.prod f n*a*(u.μ k+d) = Count.prod (High.Omit f k) n*b := by
  have b1 := (hdr k).2
  rw [←High.cancelFactor f k n lt,←h,b1]
  grind

theorem Modes.cleared (h : Modes r u) (hr : 0 < r) (p : 0 < d) (s : mag z' ≤ 90*d)
    (safe : Safe u z') (tail : ∀ i, n ≤ i → 100*d < u.μ i) :
    ∃ f, Limit f (u.response z') ∧
      High.Cleared r d u.μ (dist u z') (parts u d z') u.mass
        (fun i => mag (clear u d n z')*mag (f i)) n := by
  obtain ⟨f,l,e⟩ := h.shifted hr safe
  refine ⟨f,l,h.norm p z',h.radial s,tail,?_,?_⟩
  · intro i lt
    rw [magClear]
    rw [cancel (h.norm p z') (e i) lt,Semiring.mul_assoc]
  intro i _
  rw [magClear]
  unfold dist
  rw [Semiring.mul_assoc,e i,Semiring.mul_assoc]

theorem Modes.side (h : Modes r u) (dr : d ≤ r) (p : 0 < d) (s : mag z' ≤ 90*d)
    (safe : Safe u z') (tail : ∀ i, n ≤ i → 100*d < u.μ i) :
    High.Side d r (90^n) (mag (clear u d n z'))
      (mag (clear u d n z')*mag (u.response z')) u.jet.v := by
  have pr : 0 < r := by grind
  have nn := (YLow.spectralBounds pr (h.spectral.spectral pr)).1.nn
  refine ⟨nn,magNN _,h.qbound p s n,mul_nonneg (magNN _) (magNN _),?_⟩
  obtain ⟨f,l,e⟩ := h.cleared pr p s safe tail
  have b := (High.clearedBounds dr p h.spectral e).2.2.1
  have u0 := magNN (clear u d n z')
  by_cases k : 0 < mag (clear u d n z')
  · rw [←Semiring.mul_assoc]
    apply l.bound (mul_pos p k)
    intro j
    have w := b j
    rw [Count.sum_scale,←Semiring.mul_assoc] at w
    exact w
  have := b 0
  rw [Moments.partialSum] at this
  rw [show mag (clear u d n z')=0 by grind]
  grind

#print axioms Modes.side

end Bridge

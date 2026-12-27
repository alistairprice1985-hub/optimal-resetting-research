import ShortUnique
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}

/-- A one-sided jet test at a contact with matching slopes. -/
theorem minimumJet (hc : CompleteUnit R) (df : D f g) (dg : D g q) (rp : 0 ≤ r)
    (m : ∀ s, 0 ≤ s → f r ≤ f s) (eq : g r=0) : 0 ≤ q r := by
  by_cases h : q r < 0
  · obtain ⟨s,p,b,k,e⟩ := dg.jet _ rp
    obtain ⟨d,j,u⟩ := keepsign (show 0 < -q r by grind) (le_refl _) zero_le_one k.neg
    obtain ⟨a,ap,l,y⟩ := smaller p j
    have desc : (0:R)-f r < 0-f (r+a) := by
      apply ((D.const (0:R)).sub df).strict hc rp (by grind)
      intro x l1 l2
      have z := u (x-r) (by grind) (by grind)
      have e1 := e (x-r) (by grind) (by grind) (by grind)
      rw [show r+(x-r)=x by grind] at e1
      have := mul_pos (show 0 < x-r by grind) z
      grind
    have := m (r+a) (by grind)
    grind
  grind

/-- A moving quadratic competitor with parameter t, expanded in the rate s. -/
def trial (Z : R → Jet R) (r u v w t s : R) :=
  (Z r).v+(s-r)*((Z r).d+(s-r)*(2*t*u+t*t*v+(s-r)*(t*t*w)))

theorem support (hc : CompleteUnit R) (c : Curve Z) (rp : 0 ≤ r) (t : R)
    (m : ∀ s, 0 ≤ s → (Z s).v ≤ trial Z r u v w t s) :
    (Z r).dd ≤ 2*(2*t*u+t*t*v) := by
  let a := 2*t*u+t*t*v
  let b := t*t*w
  let j := fun s => s-r
  let g := fun s => (Z r).d+2*j s*a+3*j s*j s*b
  let q := fun s => 2*a+6*j s*b
  have z : D j (fun _ => 1) := (D.id.sub (D.const r)).eq (by intros; grind)
  have df : D (trial Z r u v w t) g := by
    apply ((D.const (Z r).v).add (z.mul ((D.const (Z r).d).add
      (z.mul ((D.const a).add (z.mul (D.const b))))))).eq
    intro s _
    unfold g; grind
  have dg : D g q := by
    apply (((D.const (Z r).d).add (((D.const 2).mul z).mul (D.const a))).add
      ((((D.const 3).mul z).mul z).mul (D.const b))).eq
    intro s _
    unfold q; grind
  have h := minimumJet hc (df.sub c.diff) (dg.sub c.twice) rp
    (by intro s sp; have := m s sp; unfold trial at *; grind)
    (by unfold g j; grind)
  unfold q a j at h
  grind

theorem variational (hc : CompleteUnit R) (c : Curve Z) (rp : 0 ≤ r) (vp : 0 < v)
    (m : ∀ t s, 0 ≤ s → (Z s).v ≤ trial Z r u v w t s) :
    2*u^2 ≤ (-(Z r).dd)*v := by
  let t := -u*v⁻¹
  have j : t*v= -u := by
    have := congrArg ((-u)*·) (Field.inv_mul_cancel (show v ≠ 0 by grind))
    unfold t; grind
  have a := congrArg (·*u) j
  have b := congrArg (·*t*v) j
  have := mul_le_mul_of_nonneg_right (support hc c rp t (m t)) (le_of_lt vp)
  grind

#print axioms variational
end InverseArm

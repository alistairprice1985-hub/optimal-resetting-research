import Count
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

variable {w v r z : R}

/-- Center Z on real axis. w + i v is the interior anchor;
    r is the disk radius Z-a/4. -/
structure Disk (Z a w v r : R) : Prop where
  pos : 0 < a
  size : a ≤ Z
  radius : 4*r = 4*Z-a
  near : 16*((w-a)^2+v^2) ≤ a^2

def den (Z r z w v : R) := (r^2-(Z-w)*(Z-z))^2 + v^2*(Z-z)^2
def num (r z w v : R) := r^2*((w-z)^2+v^2)

/-- Squared modulus of a disk Blaschke factor at w+iv for a real zero z. -/
def factor (Z r z w v : R) := num r z w v / den Z r z w v

theorem defect (Z r z w v : R) :
    den Z r z w v - num r z w v =
    (r^2-((Z-w)^2+v^2))*(r^2-(Z-z)^2) := by
  unfold den num; grind

theorem Disk.box (d : Disk Z a w v r) : 3*a ≤ 4*w ∧ 4*w ≤ 5*a ∧ v^2 ≤ a^2 := by
  have t := d.near
  have q := sq_nonneg (a:=v)
  have h := sq_nonneg (a:=w-a)
  have p := sq_nonneg (a:=4*(w-a)+a)
  have m := sq_nonneg (a:=4*(w-a)-a)
  have u := d.pos
  exact ⟨(mul_le_mul_iff_of_pos_left u).mp (by grind),
    (mul_le_mul_iff_of_pos_left u).mp (by grind),by grind⟩

theorem Disk.anchor (d : Disk Z a w v r) :
    Z*a ≤ 2*(r^2-((Z-w)^2+v^2)) := by
  have u := d.pos
  have h := d.size
  have n := d.near
  have e := d.radius
  have es : 16*r^2 = (4*Z-a)^2 := by rw [←e]; grind
  have esl : 16*r^2 ≤ (4*Z-a)^2 := by rw [es]; exact le_refl _
  have esr : (4*Z-a)^2 ≤ 16*r^2 := by rw [es]; exact le_refl _
  clear e es
  have t := mul_le_mul_of_nonneg_left d.box.1 (show 0 ≤ Z-a by grind)
  have l := mul_le_mul_of_nonneg_left h (show 0 ≤ a by grind)
  grind

theorem Disk.real (d : Disk Z a w v r) (l : a ≤ z) (h : z ≤ Z) :
    Z*z ≤ 2*(r^2-(Z-z)^2) := by
  have u := d.pos
  have p := product (show 0 ≤ 3*z by grind) (show 0 ≤ 3*Z by grind)
    (show 3*z ≤ 4*z-a by grind) (show 3*Z ≤ 8*Z-4*z-a by grind)
  have t := mul_nonneg (show 0 ≤ Z by grind) (show 0 ≤ z by grind)
  have e := d.radius
  have es : 16*r^2 = (4*Z-a)^2 := by rw [←e]; grind
  have esl : 16*r^2 ≤ (4*Z-a)^2 := by rw [es]; exact le_refl _
  have esr : (4*Z-a)^2 ≤ 16*r^2 := by rw [es]; exact le_refl _
  clear e es
  grind

theorem Disk.boundDen (d : Disk Z a w v r) (l : a ≤ z) (h : z ≤ Z) :
    den Z r z w v ≤ 10*(Z*z)^2 := by
  obtain ⟨lw,hw,vv⟩ := d.box
  have u := d.pos
  have e := d.radius
  have es : 16*r^2 = (4*Z-a)^2 := by rw [←e]; grind
  have esl : 16*r^2 ≤ (4*Z-a)^2 := by rw [es]; exact le_refl _
  have esr : (4*Z-a)^2 ≤ 16*r^2 := by rw [es]; exact le_refl _
  clear e es
  have p := mul_le_mul_of_nonneg_left (show 4*w ≤ 5*z by grind)
    (show 0 ≤ Z by grind)
  have q := mul_nonneg (show 0 ≤ w by grind) (show 0 ≤ Z-z by grind)
  have j := mul_nonneg (show 0 ≤ w by grind) (show 0 ≤ z by grind)
  have k := mul_le_mul_of_nonneg_left l (show 0 ≤ Z by grind)
  have t := mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ Z by grind)
  have m := mul_le_mul_of_nonneg_left d.size (show 0 ≤ a by grind)
  have sq := sq_nonneg (a:=a)
  have f : 0 ≤ r^2-(Z-w)*(Z-z) := by grind
  have g : r^2-(Z-w)*(Z-z) ≤ 3*Z*z := by grind
  have g2 := product f f g g
  have uv : v^2 ≤ z^2 := by
    have := product (show 0 ≤ a by grind) (show 0 ≤ a by grind) l l
    grind
  have uz : (Z-z)^2 ≤ Z^2 := by
    have := product (show 0 ≤ Z-z by grind) (show 0 ≤ Z-z by grind)
      (show Z-z ≤ Z by grind) (show Z-z ≤ Z by grind)
    grind
  have v2 := product (sq_nonneg (a:=v)) (sq_nonneg (a:=Z-z)) uv uz
  unfold den; grind

theorem Disk.boundNum (d : Disk Z a w v r) (l : a ≤ z) (h : z ≤ Z) :
    Z*a*(Z*z) ≤ 4*(den Z r z w v - num r z w v) := by
  have u := d.pos
  have zz := mul_nonneg (show 0 ≤ Z by grind) (show 0 ≤ z by grind)
  have za := mul_nonneg (show 0 ≤ Z by grind) (show 0 ≤ a by grind)
  have := product za zz d.anchor (d.real l h)
  rw [defect]; grind

theorem Disk.budget (d : Disk Z a w v r) (l : a ≤ z) (h : z ≤ Z) :
    0 ≤ factor Z r z w v ∧ factor Z r z w v ≤ 1 ∧
      a ≤ 40*z*(1-factor Z r z w v) := by
  let q := den Z r z w v
  let b := num r z w v
  have v1 := d.pos
  have vz : 0 < Z := by grind
  have px := mul_pos vz (show 0 < z by grind)
  have pa := mul_pos vz v1
  have pn : 0 ≤ b := by
    unfold b num
    have := sq_nonneg (a:=w-z)
    have := sq_nonneg (a:=v)
    exact mul_nonneg (sq_nonneg (a:=r)) (by grind)
  have pn1 : Z*a*(Z*z) ≤ 4*(q-b) := d.boundNum l h
  have vq := mul_pos pa px
  have pq : 0 < q := by grind
  have eq : q*factor Z r z w v = b := by
    change q*(b/q) = b
    rw [Field.div_eq_mul_inv]
    have := Field.inv_mul_cancel (a:=q) (by grind)
    grind
  have f1 := (mul_le_mul_iff_of_pos_left pq).mp (show q*0 ≤ q*factor Z r z w v by grind)
  have f2 := (mul_le_mul_iff_of_pos_left pq).mp (show q*factor Z r z w v ≤ q*1 by grind)
  refine ⟨f1,f2,(mul_le_mul_iff_of_pos_left pq).mp ?_⟩
  have j := mul_le_mul_of_nonneg_right (d.boundDen l h) (show 0 ≤ a by grind)
  have k := mul_le_mul_of_nonneg_right pn1 (show 0 ≤ 10*z by grind)
  change q*a ≤ q*(40*z*(1-factor Z r z w v))
  change q*a ≤ 10*(Z*z)^2*a at j
  have eqz := congrArg (fun t => 40*z*t) eq
  dsimp only at eqz
  grind

#print axioms Disk.budget

end Count

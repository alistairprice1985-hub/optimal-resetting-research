import CountDisk
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

variable {w v r : R}

def Band (x : Nat → R) (n : Nat) (a Z : R) :=
  ∀ i, i < n → a ≤ x i ∧ x i ≤ Z

/-- Product obtained by exponentiating Jensen at the large-rate center. -/
def Jensen (x : Nat → R) (n : Nat) (Z A : R) :=
  ∃ p : Nat, (p:R) ≤ A ∧ 1 ≤ prod (fun i => 1-x i/Z) n * 2^p

/-- Product obtained after dividing the disk function by the factors
    corresponding to a finite multiset, and applying the maximum principle. -/
def Blaschke (x : Nat → R) (n : Nat) (Z a B : R) :=
  ∃ w v r, Disk Z a w v r ∧ ∃ p : Nat, (p:R) ≤ B ∧
    1 ≤ prod (fun i => factor Z r (x i) w v) n * 2^p

def Pay (x : Nat → R) (n : Nat) (a b : R) :=
  ∃ f : Nat → R, partialSum f n ≤ b ∧ ∀ i, i < n → 0 ≤ f i ∧ a ≤ x i*f i

theorem high (ha : 0 < a) (hz : a ≤ Z) (band : Band x n a Z)
    (hA : 1 ≤ A) (je : Jensen x n Z A) : partialSum x n ≤ 3*A*Z := by
  obtain ⟨p,v,e⟩ := je
  have pos := lt_of_lt_of_le ha hz
  let g := fun i => 1-x i/Z
  have eq : ∀ i, Z*losses g i = x i := by
    intro i
    unfold losses g
    rw [Field.div_eq_mul_inv]
    have := Field.inv_mul_cancel (a:=Z) (by grind)
    grind
  have z : ∀ i, i < n → 0 ≤ g i ∧ g i ≤ 1 := by
    intro i hi
    have t := eq i
    unfold losses at t
    obtain ⟨l,u⟩ := band i hi
    exact ⟨(mul_le_mul_iff_of_pos_left pos).mp (by grind),
      (mul_le_mul_iff_of_pos_left pos).mp (by grind)⟩
  have r := cost z e
  have q := mul_le_mul_of_nonneg_left r (show 0 ≤ Z by grind)
  have k := mul_le_mul_of_nonneg_left (show 2*(p:R)+1 ≤ 3*A by grind)
    (show 0 ≤ Z by grind)
  rw [←sum_scale] at q
  have f : (fun i => Z*losses g i) = x := funext eq
  rw [f] at q
  grind

theorem low (band : Band x n a Z) (hB : 1 ≤ B)
    (bl : Blaschke x n Z a B) : Pay x n a (120*B) := by
  obtain ⟨w,v,r,d,p,u,e⟩ := bl
  let f := fun i => factor Z r (x i) w v
  have t : ∀ i, i < n → 0 ≤ f i ∧ f i ≤ 1 ∧ a ≤ 40*x i*(1-f i) :=
    fun i hi => d.budget (band i hi).1 (band i hi).2
  have q := cost (x:=f) (n:=n) (fun i hi => ⟨(t i hi).1,(t i hi).2.1⟩) e
  refine ⟨fun i => 40*losses f i,?_,?_⟩
  · rw [sum_scale]; grind
  · intro i hi
    obtain ⟨_,v1,v2⟩ := t i hi
    unfold losses; grind

theorem low_shift (head : a ≤ x 0) (hB : 1 ≤ B)
    (band : Band y n a Z) (bl : Blaschke y n Z a B)
    (le : ∀ i, i < n → y i ≤ x (i+1)) : Pay x (n+1) a (121*B) := by
  obtain ⟨f,v,e⟩ := low band hB bl
  let g := fun i : Nat => Nat.casesOn (motive:=fun _ => R) i (1:R) f
  refine ⟨g,?_,?_⟩
  · rw [sum_head]
    change 1+partialSum f n ≤ _
    grind
  · intro i hi
    cases i with
    | zero => change 0 ≤ (1:R) ∧ a ≤ x 0 * 1; grind
    | succ i =>
      obtain ⟨l,r⟩ := e i (by omega)
      exact ⟨l,le_trans r (mul_le_mul_of_nonneg_right (le i (by omega)) l)⟩

theorem one {A D : R} (ha : 1 ≤ A) (hd : 1 ≤ D) : 1 ≤ A*D := by
  have := mul_le_mul_of_nonneg_right ha (show 0 ≤ D by grind)
  grind

theorem middle (ha : 1 ≤ 1024*a) (hz : a ≤ Z)
    (hA : 1 ≤ A) (hd : 1 ≤ D) (band : Band x n a Z)
    (je : Jensen x n Z A) (pay : Pay x n a (121*(A*D))) :
    (n:R)^2 ≤ 400000*A^2*Z*D := by
  have p : 0 < a := by grind
  have b := one hA hd
  have v := high p hz band hA je
  obtain ⟨f,costs,l⟩ := pay
  have st := weights (show 0 ≤ a by grind) (show 0 < 121*(A*D) by grind)
    (fun i hi => ⟨lt_of_lt_of_le p (band i hi).1,(l i hi).2⟩) v costs
  have k := mul_le_mul_of_nonneg_right ha (sq_nonneg (a:=(n:R)))
  have q := mul_nonneg (show 0 ≤ Z by grind) (show 0 ≤ A*D by grind)
  have := mul_nonneg (show 0 ≤ A by grind) q
  grind

theorem direct (ha : 1 ≤ 1024*a) (hz : a ≤ Z)
    (hA : 1 ≤ A) (hd : 1 ≤ D) (band : Band x n a Z)
    (je : Jensen x n Z A) (bl : Blaschke x n Z a (A*D)) :
    (n:R)^2 ≤ 400000*A^2*Z*D := by
  have b := one hA hd
  obtain ⟨f,l,q⟩ := low band b bl
  exact middle ha hz hA hd band je ⟨f,by grind,q⟩

#print axioms direct

end Count

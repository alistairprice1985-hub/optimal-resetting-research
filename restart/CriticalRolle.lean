import CriticalCalc
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}

def W (f g u v : R → R) := fun x => g x*u x-f x*v x

theorem denom {x y : R} (hy : 0 < y) : x/y*y = x := by
  rw [Field.div_eq_mul_inv]
  have := Field.inv_mul_cancel (a:=y) (by grind)
  grind

theorem attain (hc : CompleteUnit R) (ab : a < b) (hf : Expr f) (hu : Expr u)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x/u x ≤ f y/u y := by
  let L := fun s => a+s*(b-a)
  have el : Expr L := (Expr.const a).add (Expr.id.mul (Expr.const _))
  have hba : 0 < b-a := by grind
  have seg : ∀ s, 0 ≤ s → s ≤ 1 → a ≤ L s ∧ L s ≤ b := by
    intro s hs ht
    have := mul_nonneg hs (show 0 ≤ b-a by grind)
    have := mul_le_mul_of_nonneg_right ht (show 0 ≤ b-a by grind)
    unfold L; grind
  have p : ∀ s, 0 ≤ s → s ≤ 1 → 0 < u (L s) :=
    fun s h k => pos _ (seg s h k).1 (seg s h k).2
  let M := fun s => f (L s)/u (L s)
  have eq : ∀ s, 0 ≤ s → s ≤ 1 → M s*u (L s) = f (L s) :=
    fun s h k => denom (p s h k)
  have ex : Attains M := by
    apply extreme hc M
    intro x y hx hx1 cmp
    let G := fun s => f (L s) - M y * u (L s)
    have hp : 0 < G x := by
      have := mul_lt_mul_of_pos_right cmp (p x hx hx1)
      unfold G; rw [←eq x hx hx1]; grind
    have hg : Expr G := (hf.comp el).sub ((Expr.const _).mul (hu.comp el))
    obtain ⟨w,bw,ew⟩ := hg.regular x
    obtain ⟨d,hd,h⟩ := keepsign hp (t:=0) (by grind) zero_le_one bw
    refine ⟨d,hd,?_⟩
    intro z hz hz1 lo hi
    have k := h (z-x) (by grind) (by grind)
    rw [←ew, show x+(z-x)=z by grind] at k
    unfold G at k
    rw [←eq z hz hz1] at k
    exact (mul_lt_mul_iff_of_pos_right (p z hz hz1)).mp (by grind)
  obtain ⟨x,hx,hx1,hmin⟩ := ex
  refine ⟨L x,(seg x hx hx1).1,(seg x hx hx1).2,?_⟩
  intro y lo hi
  let s := (y-a)*(b-a)⁻¹
  have e : L s = y := by
    have := Field.inv_mul_cancel (a:=b-a) (by grind)
    unfold L s; grind
  have h := hmin s (mul_nonneg (by grind) (show 0 ≤ (b-a)⁻¹ by
    have := inv_pos_iff.mpr hba; grind)) ((mul_le_mul_iff_of_pos_right hba).mp (by unfold L at e; grind))
  unfold M at h
  rw [e] at h
  exact h

theorem localZero (df : Diff f g) (du : Diff u v) {x : R}
    (lo : a < x) (hi : x < b)
    (pos : ∀ y, a ≤ y → y ≤ b → 0 < u y)
    (mn : ∀ y, a ≤ y → y ≤ b → f x/u x ≤ f y/u y) : W f g u v x = 0 := by
  obtain ⟨ε,hε,l,r⟩ := smaller (show 0 < x-a by grind) (show 0 < b-x by grind)
  obtain ⟨w,bw,ew⟩ := df x
  obtain ⟨z,bz,ez⟩ := du x
  apply fermat (t:=(0:R)) (by grind) zero_le_one hε
    ((bw.mul (Bdd.const (u x))).add (bz.mul (Bdd.const (f x))).neg)
  intro h hl hr
  have hx := pos x (by grind) (by grind)
  have hy := pos (x+h) (by grind) (by grind)
  have k := Chain.clear (c:=0) (mul_pos hx hy) (mn (x+h) (by grind) (by grind))
  rw [ew,ez] at k
  unfold W; grind

theorem rolleNeg (hc : CompleteUnit R) (ab : a < b) (hf : Expr f) (hu : Expr u)
    (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) (l : f a = 0) (r : f b = 0)
    (neg : ∃ y, a ≤ y ∧ y ≤ b ∧ f y < 0) :
    ∃ x, a < x ∧ x < b ∧ W f g u v x = 0 := by
  obtain ⟨y,lo,hi,hn⟩ := neg
  obtain ⟨x,hx,hx1,mn⟩ := attain hc ab hf hu pos
  have d := Chain.clear (c:=0) (mul_pos (pos x hx hx1) (pos y lo hi)) (mn y lo hi)
  have h := mul_neg_of_neg_of_pos hn (pos x hx hx1)
  have ne : f x ≠ 0 := by intro e; rw [e] at d; grind
  have s : a < x := by grind
  have t : x < b := by grind
  exact ⟨x,s,t,localZero df du s t pos mn⟩

theorem rolle (hc : CompleteUnit R) (ab : a < b) (hf : Expr f) (hu : Expr u)
    (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) (l : f a = 0) (r : f b = 0) :
    ∃ x, a < x ∧ x < b ∧ W f g u v x = 0 := by
  by_cases h : ∃ y, a ≤ y ∧ y ≤ b ∧ f y < 0
  · exact rolleNeg hc ab hf hu df du pos l r h
  by_cases j : ∃ y, a ≤ y ∧ y ≤ b ∧ 0 < f y
  · obtain ⟨y,hy,h1,e⟩ := j
    obtain ⟨x,p,q,z⟩ := rolleNeg hc ab ((Expr.const 0).sub hf) hu
      ((Diff.const 0).sub df) du pos (by grind) (by grind) ⟨y,hy,h1,by grind⟩
    exact ⟨x,p,q,by unfold W at *; grind⟩
  have all : ∀ y, a ≤ y → y ≤ b → f y = 0 := by
    intro y hy h1
    have l : ¬ f y < 0 := fun k => h ⟨y,hy,h1,k⟩
    have r : ¬ 0 < f y := fun k => j ⟨y,hy,h1,k⟩
    grind
  obtain ⟨d,hd,hb,_⟩ := smaller (show 0 < b-a by grind) (zero_lt_one (R:=R))
  refine ⟨a+d,by grind,by grind,localZero df du (by grind) (by grind) pos ?_⟩
  intro y hy h1
  rw [all (a+d) (by grind) (by grind),all y hy h1,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  grind

/-- A vanishing rational derivative propagates an endpoint zero. -/
theorem propagate (hc : CompleteUnit R) (ab : a < b) (hf : Expr f) (hu : Expr u)
    (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) (l : f a = 0 ∨ f b = 0)
    (h : ∀ x, a < x → x < b → W f g u v x = 0) : f a = 0 ∧ f b = 0 := by
  let c := f a / u a
  let d := f b / u b
  let s := (d-c)/(b-a)
  let L := fun x => c + s*(x-a)
  have eL : Expr L := (Expr.const _).add ((Expr.const _).mul (lin a))
  have dL : Diff L (fun _ => s) := by
    intro x; refine ⟨_,Bdd.const 0,?_⟩; unfold L; intros; grind
  have ha : c*u a = f a := denom (pos a (by grind) (by grind))
  have hb : d*u b = f b := denom (pos b (by grind) (by grind))
  have hs : s*(b-a) = d-c := denom (by grind)
  have ea : L a = c := by unfold L; grind
  have eb : L b = d := by unfold L; grind
  obtain ⟨x,lo,hi,e⟩ := rolle hc ab (hf.sub (eL.mul hu)) hu
    (df.sub (dL.mul du)) du pos (by rw [ea,ha]; grind)
      (by rw [eb,hb]; grind)
  have k := h x lo hi
  have ux : u x ≠ 0 := by have := pos x (by grind) (by grind); grind
  have sz : s = 0 := by
    apply Minimal.cancel ux
    apply Minimal.cancel ux
    unfold W at e k
    grind
  have eq : d = c := by rw [sz] at hs; grind
  rcases l with l|l
  · have cz : c = 0 := Minimal.cancel (a:=u a) (by have := pos a (by grind) (by grind); grind) (by grind)
    rw [eq,cz] at hb
    grind
  · have dz : d = 0 := Minimal.cancel (a:=u b) (by have := pos b (by grind) (by grind); grind) (by grind)
    rw [←eq,dz] at ha
    grind
#print axioms rolle
end Critical

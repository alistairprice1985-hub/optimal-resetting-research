import SwitchBMJet
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}

theorem attain (hc : CompleteUnit R) (ab : a < b) (hf : Nice f) (hu : Nice u)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x/u x ≤ f y/u y := by
  let L := fun s => a+s*(b-a)
  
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
    have hg := (hf.sub ((Nice.const (M y)).mul hu)).diff
    obtain ⟨w,bw,ew⟩ := hg.regular (L x)
    obtain ⟨d,hd,h⟩ := keepsign hp (t:=0) (by grind) zero_le_one bw
    refine ⟨d*(b-a)⁻¹,mul_pos hd (inv_pos_iff.mpr hba),?_⟩
    intro z hz hz1 lo hi
    have l := mul_lt_mul_of_pos_right lo hba
    have u := mul_lt_mul_of_pos_right hi hba
    have d0 := congrArg (·*d) (Field.inv_mul_cancel (a:=b-a) (by grind))
    have k := h (L z-L x) (by unfold L; grind) (by unfold L; grind)
    rw [←ew, show L x+(L z-L x)=L z by grind] at k
    dsimp only at k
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

theorem rolleNeg (hc : CompleteUnit R) (ab : a < b) (hf : Nice f) (hu : Nice u)
    (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) (l : f a = 0) (r : f b = 0)
    (neg : ∃ y, a ≤ y ∧ y ≤ b ∧ f y < 0) :
    ∃ x, a < x ∧ x < b ∧ Critical.W f g u v x = 0 := by
  obtain ⟨y,lo,hi,hn⟩ := neg
  obtain ⟨x,hx,hx1,mn⟩ := attain hc ab hf hu pos
  have d := Chain.clear (c:=0) (mul_pos (pos x hx hx1) (pos y lo hi)) (mn y lo hi)
  have h := mul_neg_of_neg_of_pos hn (pos x hx hx1)
  have ne : f x ≠ 0 := by intro e; rw [e] at d; grind
  have s : a < x := by grind
  have t : x < b := by grind
  exact ⟨x,s,t,localZero df du s t pos mn⟩

theorem rolle (hc : CompleteUnit R) (ab : a < b) (hf : Nice f) (hu : Nice u)
    (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, a ≤ x → x ≤ b → 0 < u x) (l : f a = 0) (r : f b = 0) :
    ∃ x, a < x ∧ x < b ∧ Critical.W f g u v x = 0 := by
  by_cases h : ∃ y, a ≤ y ∧ y ≤ b ∧ f y < 0
  · exact rolleNeg hc ab hf hu df du pos l r h
  by_cases j : ∃ y, a ≤ y ∧ y ≤ b ∧ 0 < f y
  · obtain ⟨y,hy,h1,e⟩ := j
    obtain ⟨x,p,q,z⟩ := rolleNeg hc ab ((Nice.const 0).sub hf) hu
      ((Diff.const 0).sub df) du pos (by grind) (by grind) ⟨y,hy,h1,by grind⟩
    exact ⟨x,p,q,by unfold Critical.W at *; grind⟩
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


theorem cross (hc : CompleteUnit R) (ab : a<b) (nf : Nice f) (nu : Nice u)
    (nz : ∀ x, a≤x → x≤b → u x≠0) (l : f a=0) (r : f b=0) :
    ∃ x, a<x ∧ x<b ∧ wr u f x=0 := by
  have pos : ∀ x, a≤x → x≤b → 0<u x*u x := by
    intro x l h
    have := nz x l h
    by_cases p : 0<u x
    · exact mul_pos p p
    have := mul_pos (show 0< -u x by grind) (show 0< -u x by grind); grind
  obtain ⟨x,h,k,z⟩ := rolle hc ab (nf.mul nu) (nu.mul nu) (nf.diff.mul nu.diff)
    (nu.diff.mul nu.diff) pos (by grind) (by grind)
  refine ⟨x,h,k,?_⟩
  unfold Critical.W at z
  apply Design.cancelR (pos _ (le_of_lt h) (le_of_lt k))
  unfold wr; grind

theorem meanValue (hc : CompleteUnit R) (ab : a<b) (nf : Nice f) :
    ∃ x, a<x ∧ x<b ∧ der f x*(b-a)=f b-f a := by
  let c := (f b-f a)/(b-a)
  have q : c*(b-a)=f b-f a := denom (by grind)
  have nice := nf.sub ((Nice.const (f a)).add
    ((Nice.const c).mul (Nice.id.sub (Nice.const a))))
  obtain ⟨x,l,r,u⟩ := rolle hc ab nice (Nice.const 1) (nf.diff.sub
    ((Diff.const (f a)).add ((Diff.const c).mul (Diff.id.sub (Diff.const a))))) (Diff.const 1)
      (by intros; grind) (by grind) (by grind)
  unfold Critical.W at u
  refine ⟨x,l,r,?_⟩
  have e : der f x=c := by grind
  rw [e]; exact q

#print axioms cross
end Switch.BM

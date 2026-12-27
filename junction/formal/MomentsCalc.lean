import MomentsNodes
import Compact
open Upper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Local differentiability on the positive real axis, expressed with
    bounded second-order remainder. No estimates across zero required. -/
def Der (f df : R → R) :=
  ∀ x, 0 < x → ∃ d : R, 0 < d ∧ ∃ u : Fn R, Bdd u ∧
    ∀ h, -d < h → h < d → f (x+h) = f x + h*(df x + h*u 0 h)

variable {f g u v : R → R} {a b : R}
theorem Der.eq (d : Der f g) (h : ∀ x, g x = v x) : Der f v :=
  (show g = v from funext h) ▸ d

theorem Der.const (a : R) : Der (fun _ => a) (fun _ => 0) :=
  fun _ _ => ⟨1,zero_lt_one,_,Bdd.const 0,by intros; grind⟩

theorem Der.id : Der (fun x : R => x) (fun _ => 1) :=
  fun _ _ => ⟨1,zero_lt_one,_,Bdd.const 0,by intros; grind⟩

theorem Der.add (d : Der f g) (e : Der u v) :
    Der (fun x => f x + u x) (fun x => g x + v x) := by
  intro x hx
  obtain ⟨l,hl,a,ha,A⟩ := d x hx
  obtain ⟨r,hr,c,hc,C⟩ := e x hx
  obtain ⟨y,hy,yl,yr⟩ := smaller hl hr
  refine ⟨y,hy,_,ha.add hc,?_⟩
  intro h s t
  dsimp only
  rw [A h (by grind) (by grind),C h (by grind) (by grind)]
  grind

theorem Der.sub (d : Der f g) (e : Der u v) :
    Der (fun x => f x - u x) (fun x => g x - v x) := by
  intro x hx
  obtain ⟨l,hl,a,ha,A⟩ := d x hx
  obtain ⟨r,hr,c,hc,C⟩ := e x hx
  obtain ⟨y,hy,yl,yr⟩ := smaller hl hr
  refine ⟨y,hy,_,ha.add hc.neg,?_⟩
  intro h s t
  dsimp only
  rw [A h (by grind) (by grind),C h (by grind) (by grind)]
  grind

theorem Der.mul (d : Der f g) (e : Der u v) :
    Der (fun x => f x*u x) (fun x => g x*u x+f x*v x) := by
  intro x hx
  obtain ⟨l,hl,a,ha,A⟩ := d x hx
  obtain ⟨r,hr,c,hc,C⟩ := e x hx
  obtain ⟨y,hy,yl,yr⟩ := smaller hl hr
  have ad := (Bdd.const (g x)).add (Bdd.rate.mul ha)
  have cd := (Bdd.const (v x)).add (Bdd.rate.mul hc)
  refine ⟨y,hy,_,((ha.mul (Bdd.const (u x))).add (hc.mul (Bdd.const (f x)))).add
    (ad.mul cd),?_⟩
  intro h s t
  dsimp only
  rw [A h (by grind) (by grind),C h (by grind) (by grind)]
  grind

theorem Der.minimum (d : Der f g) (hc : CompleteUnit R) (ha : 0 < a) (ab : a < b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  let L := fun s => a+s*(b-a)
  have p : 0 < b-a := by grind
  have seg : ∀ s, 0 ≤ s → s ≤ 1 → a ≤ L s ∧ L s ≤ b := by
    intro s l t
    have := mul_nonneg l (show 0 ≤ b-a by grind)
    have := mul_le_mul_of_nonneg_right t (show 0 ≤ b-a by grind)
    unfold L; grind
  have e : Attains (fun s => f (L s)) := by
    apply extreme hc
    intro x y h j cmp
    have k := seg x h j
    obtain ⟨r,hr,w,hw,W⟩ := d (L x) (by grind)
    obtain ⟨s,hs,H⟩ := keepsign (show 0 < f (L x)-f (L y) by grind)
      (t:=(0:R)) (by grind) zero_le_one ((Bdd.const (g (L x))).add (Bdd.rate.mul hw))
    obtain ⟨t,ht,tr,ts⟩ := smaller hr hs
    refine ⟨t*(b-a)⁻¹,mul_pos ht (inv_pos_iff.mpr p),?_⟩
    intro z hz hz1 lo hi
    have u := (lt_mul_inv_iff_mul_lt _ _ p).mp
      (show z-x < t*(b-a)⁻¹ by grind)
    have v := (lt_mul_inv_iff_mul_lt _ _ p).mp
      (show x-z < t*(b-a)⁻¹ by grind)
    have ne : L z-L x = (z-x)*(b-a) := by unfold L; grind
    have w := H (L z-L x) (by grind) (by grind)
    have m := W (L z-L x) (by grind) (by grind)
    rw [show L x+(L z-L x) = L z by grind] at m
    grind
  obtain ⟨x,h,j,mn⟩ := e
  refine ⟨L x,(seg x h j).1,(seg x h j).2,?_⟩
  intro y lo hi
  let s := (y-a)*(b-a)⁻¹
  have eq : L s = y := by
    have := Field.inv_mul_cancel (a:=b-a) (by grind)
    unfold L s; grind
  have z := mn s (mul_nonneg (by grind) (show 0 ≤ (b-a)⁻¹ by
    have := inv_pos_iff.mpr p; grind)) ((mul_le_mul_iff_of_pos_right p).mp (by unfold L at eq; grind))
  dsimp only at z
  rw [eq] at z
  exact z

theorem Der.interior (d : Der f g) {x : R} (ha : 0 < a) (l : a < x) (r : x < b)
    (mn : ∀ y, a ≤ y → y ≤ b → f x ≤ f y) : g x = 0 := by
  obtain ⟨s,hs,sl,sr⟩ := smaller (show 0 < x-a by grind) (show 0 < b-x by grind)
  obtain ⟨t,ht,w,hw,W⟩ := d x (by grind)
  obtain ⟨z,hz,za,zb⟩ := smaller hs ht
  apply fermat (t:=(0:R)) (by grind) zero_le_one hz hw
  intro h p q
  have h1 := mn (x+h) (by grind) (by grind)
  rw [W h (by grind) (by grind)] at h1
  grind

theorem Der.negative (d : Der f g) (hc : CompleteUnit R) (ha : 0 < a) (ab : a < b)
    (l : f a = 0) (r : f b = 0) (neg : ∃ y, a ≤ y ∧ y ≤ b ∧ f y < 0) :
    ∃ x, a < x ∧ x < b ∧ g x = 0 := by
  obtain ⟨y,lo,hi,n⟩ := neg
  obtain ⟨x,v,w,m⟩ := d.minimum hc ha ab
  have ne := m y lo hi
  have A : a < x := by grind
  have B : x < b := by grind
  exact ⟨x,A,B,d.interior ha A B m⟩

theorem Der.rolle (d : Der f g) (hc : CompleteUnit R) (ha : 0 < a) (ab : a < b)
    (l : f a = 0) (r : f b = 0) : ∃ x, a < x ∧ x < b ∧ g x = 0 := by
  by_cases h : ∃ y, a ≤ y ∧ y ≤ b ∧ f y < 0
  · exact d.negative hc ha ab l r h
  by_cases j : ∃ y, a ≤ y ∧ y ≤ b ∧ 0 < f y
  · obtain ⟨y,hy,h1,e⟩ := j
    obtain ⟨x,p,q,z⟩ := ((Der.const 0).sub d).negative hc ha ab
      (by grind) (by grind) ⟨y,hy,h1,by grind⟩
    exact ⟨x,p,q,by grind⟩
  have all : ∀ y, a ≤ y → y ≤ b → f y = 0 := by
    intro y hy h1
    have l : ¬ f y < 0 := fun k => h ⟨y,hy,h1,k⟩
    have r : ¬ 0 < f y := fun k => j ⟨y,hy,h1,k⟩
    grind
  obtain ⟨z,hz,hb,_⟩ := smaller (show 0 < b-a by grind) (zero_lt_one (R:=R))
  refine ⟨a+z,by grind,by grind,d.interior (b:=b) ha (by grind) (by grind) ?_⟩
  intro y lo hi
  rw [all (a+z) (by grind) (by grind),all y lo hi]
  exact le_refl _

theorem Der.decreases (d : Der f g) (hc : CompleteUnit R) (ha : 0 < a)
    (ab : a ≤ b) (h : ∀ x, a < x → x < b → g x ≤ 0) : f b ≤ f a := by
  by_cases e : a = b
  · rw [e]; exact le_refl _
  have p : 0 < b-a := by grind
  have s := ((Der.const (b-a)).mul (d.sub (Der.const (f a)))).sub
    ((Der.const (f b-f a)).mul (Der.id.sub (Der.const a)))
  obtain ⟨x,l,r,z⟩ := s.rolle hc ha (by grind : a < b) (by grind) (by grind)
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b-a by grind) (h x l r)
  grind

end Moments

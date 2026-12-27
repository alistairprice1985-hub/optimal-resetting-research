import MomentsCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}

def Local (f : R→R) (a b : R) : Prop :=
  ∀ x,a≤x → x≤b → ∃ g d : R, 0<d ∧ ∃ u : Fn R,Bdd u ∧
    ∀ h,-d<h → h<d → f (x+h)=f x+h*(g+h*u 0 h)

theorem minimum (d : Local f a b) (hc : CompleteUnit R) (ab : a < b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  let L := fun s => a+s*(b-a)
  have p : 0 < b-a := by grind (ematch := 0)
  have seg : ∀ s, 0 ≤ s → s ≤ 1 → a ≤ L s ∧ L s ≤ b := by
    intro s l t
    have := mul_nonneg l (show 0 ≤ b-a by grind (ematch := 0))
    have := mul_le_mul_of_nonneg_right t (show 0 ≤ b-a by grind (ematch := 0))
    unfold L; grind (ematch := 0)
  have e : Attains (fun s => f (L s)) := by
    apply extreme hc
    intro x y h j cmp
    have k := seg x h j
    obtain ⟨q,r,hr,w,hw,W⟩ := d (L x) k.1 k.2
    obtain ⟨s,hs,H⟩ := keepsign (show 0 < f (L x)-f (L y) by grind (ematch := 0))
      (t:=(0:R)) (by grind (ematch := 0)) zero_le_one ((Bdd.const q).add (Bdd.rate.mul hw))
    obtain ⟨t,ht,tr,ts⟩ := smaller hr hs
    refine ⟨t*(b-a)⁻¹,mul_pos ht (inv_pos_iff.mpr p),?_⟩
    intro z hz hz1 lo hi
    have u := (lt_mul_inv_iff_mul_lt _ _ p).mp
      (show z-x < t*(b-a)⁻¹ by grind (ematch := 0))
    have v := (lt_mul_inv_iff_mul_lt _ _ p).mp
      (show x-z < t*(b-a)⁻¹ by grind (ematch := 0))
    have ne : L z-L x = (z-x)*(b-a) := by unfold L; grind (ematch := 0)
    have w := H (L z-L x) (by grind (ematch := 0)) (by grind (ematch := 0))
    have m := W (L z-L x) (by grind (ematch := 0)) (by grind (ematch := 0))
    rw [show L x+(L z-L x) = L z by grind (ematch := 0)] at m
    grind (ematch := 0)
  obtain ⟨x,h,j,mn⟩ := e
  refine ⟨L x,(seg x h j).1,(seg x h j).2,?_⟩
  intro y lo hi
  let s := (y-a)*(b-a)⁻¹
  have eq : L s = y := by
    have := Field.inv_mul_cancel (a:=b-a) (by grind (ematch := 0))
    unfold L s; grind (ematch := 0)
  have z := mn s (mul_nonneg (by grind (ematch := 0)) (show 0 ≤ (b-a)⁻¹ by
    have := inv_pos_iff.mpr p; grind (ematch := 0))) ((mul_le_mul_iff_of_pos_right p).mp (by unfold L at eq; grind (ematch := 0)))
  dsimp only at z
  rw [eq] at z
  exact z

/-- Compare a function with a reflected majorant with twice the speed. -/
theorem mirror {F G : R→R} (hc : CompleteUnit R) (p : Der f g) (u : Der F G)
    (a0 : 0<a) (ab : a≤b) (r : 0<s-2*b)
    (hi : ∀ x,a≤x → x≤b → 0≤ -2*G (s-2*x)-A*g x)
    (e : A*f a≤F (s-2*a)) : A*f b≤F (s-2*b) := by
  let H (x : R) := F (s-2*x)-A*f x
  let J (x : R) := -2*G (s-2*x)-A*g x
  have exp (x : R) (l : a≤x) (w : x≤b) :
      ∃ d : R,0<d ∧ ∃ v : Fn R,Bdd v ∧ ∀ h,-d<h → h<d →
      H (x+h)=H x+h*(J x+h*v 0 h) := by
    obtain ⟨i,o,m,h,m₀⟩ := p x (by grind (ematch := 0))
    obtain ⟨j,q,n,k,n₀⟩ := u (s-2*x) (by grind (ematch := 0))
    obtain ⟨t,ht,l₁,l₂⟩ := smaller o q
    obtain ⟨c,hc₀,cl,_⟩ := smaller ht zero_lt_one
    let d := c*(2:R)⁻¹
    have dd : 2*d=c := by
      unfold d
      rw [show 2*(c*(2:R)⁻¹)=2*(2:R)⁻¹*c by grind (ematch := 0),Field.mul_inv_cancel (by grind (ematch := 0))];grind (ematch := 0)
    classical
    let V (x y : R) := if -d<y ∧ y<d then 4*n x (-2*y)-A*m x y else 0
    have vb : Bdd V := by
      obtain ⟨b₁,h₁,w₁⟩ := k
      obtain ⟨b₂,h₂,w₂⟩ := (Bdd.const A).mul h
      refine ⟨4*b₁+b₂,by grind (ematch := 0),?_⟩
      intro l y i j a b
      unfold V
      split
      · have u₁ := w₁ _ (-2*y) i j (by grind (ematch := 0)) (by grind (ematch := 0))
        have u₂ := w₂ _ _ i j a b
        dsimp only at u₂
        grind (ematch := 0)
      grind (ematch := 0)
    refine ⟨d,by grind (ematch := 0),V,vb,?_⟩
    intro y i j
    unfold H J V
    rw [if_pos ⟨i,j⟩,show s-2*(x+y)=s-2*x+ -2*y by grind (ematch := 0),
      n₀ (-2*y) (by grind (ematch := 0)) (by grind (ematch := 0)),m₀ y (by grind (ematch := 0)) (by grind (ematch := 0))]
    grind (ematch := 0)
  by_cases z : a=b
  · rw [←z];exact e
  apply Classical.byContradiction
  intro bad
  have hb : H b<0 := by unfold H;grind (ematch := 0)
  let m := (-H b)*(b+1)⁻¹
  have mp : 0<m := mul_pos (by grind (ematch := 0)) (inv_pos_iff.mpr (by grind (ematch := 0)))
  have me : m*(b+1)= -H b := by
    unfold m
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind (ematch := 0)),Semiring.mul_one]
  let T (x:R) := H x + m*(x-a)
  have j : Local T a b := by
    intro x i j
    obtain ⟨d,l,v,hv,ex⟩ := exp _ i j
    exact ⟨J x+m,d,l,v,hv,fun h p q=>by unfold T;rw [ex h p q];grind (ematch := 0)⟩
  obtain ⟨x,l,h,mn⟩ := minimum j hc (by grind (ematch := 0))
  have w := mn b ab (le_refl _)
  have ja : 0≤T a := by unfold T H; grind (ematch := 0)
  have jb : T b<0 := by unfold T;have := mul_pos mp a0;grind (ematch := 0)
  have xa : a<x := by
    by_cases q : a=x
    · rw [←q] at w
      have l₀ := le_trans ja w;grind (ematch := 0)
    grind (ematch := 0)
  obtain ⟨d,i,v,t,m₀⟩ := exp _ l h
  have u : 0<J x+m := by have := hi x l h;unfold J;grind (ematch := 0)
  obtain ⟨s₁,p₁,g₁⟩ := keepsign u (t:=(0:R)) (by grind (ematch := 0)) zero_le_one t
  obtain ⟨w₀,i₁,l₁,h₁⟩ := smaller p₁ i
  obtain ⟨y,r₁,l₂,h₂⟩ := smaller i₁ (show 0<x-a by grind (ematch := 0))
  have t₀ := mn (x+ -y) (by grind (ematch := 0)) (by grind (ematch := 0))
  unfold T at t₀
  rw [m₀ (-y) (by grind (ematch := 0)) (by grind (ematch := 0))] at t₀
  have := mul_neg_of_neg_of_pos (show -y<0 by grind (ematch := 0)) (g₁ (-y) (by grind (ematch := 0)) (by grind (ematch := 0)))
  grind (ematch := 0)
end BarrierCap

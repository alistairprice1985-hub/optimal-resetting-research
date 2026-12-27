import InverseArmEnergy
import Universal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}

theorem squareDer (u : D f g) : Der (fun x => f (x*x)) (fun x => 2*x*g (x*x)) := by
  classical
  intro x xp
  have l := mul_pos xp xp
  obtain ⟨d,p,v,b,e⟩ := u.jet _ (le_of_lt l)
  obtain ⟨A,ap,h⟩ := b
  obtain ⟨r,rp,rd,r1⟩ := smaller p (zero_lt_one (R:=R))
  have y : 0 < 2*x+1 := by grind
  obtain ⟨k,kp,j,kl⟩ := smaller (mul_pos rp (inv_pos_iff.mpr y)) (zero_lt_one (R:=R))
  have sm := (lt_mul_inv_iff_mul_lt _ _ y).mp j
  let rem := fun (_ : R) a => if -k < a ∧ a < k then v 0 (a*(2*x+a)) else 0
  have q (a : R) (al : -k < a) (au : a < k) : -r ≤ a*(2*x+a) ∧ a*(2*x+a) ≤ r := by
    have := Universal.interval (show -k ≤ a by grind) (show a ≤ k by grind)
      (show -(2*x+1) ≤ 2*x+a by grind) (show 2*x+a ≤ 2*x+1 by grind)
    grind
  have w : Bdd rem := by
    refine ⟨A,ap,?_⟩
    intro t a _ _ _ _
    unfold rem
    split
    · rename_i i
      have := q a i.1 i.2
      exact h 0 _ (le_refl _) zero_le_one (by grind) (by grind)
    grind
  have b1 := (Bdd.const (2*x)).add Bdd.rate
  refine ⟨k,kp,_,(Bdd.const (g (x*x))).add ((b1.mul b1).mul w),?_⟩
  intro a al au
  have t := q a al au
  have u1 := e (a*(2*x+a)) (by grind) (by grind) (by have := sq_nonneg (a:=x+a); grind)
  rw [show x*x+a*(2*x+a)=(x+a)*(x+a) by grind] at u1
  simp only [rem,if_pos (show -k < a ∧ a < k from ⟨al,au⟩)]
  grind

theorem increasingSign (hc : CompleteUnit R) (d : Der f g) (ap : 0 < a) (s : a < b)
    (sign : ∀ x, a ≤ x → x < b → f x < 0 → g x < 0) (endp : 0 ≤ f b) :
    0 ≤ f a := by
  obtain ⟨x,l,h,m⟩ := d.minimum hc ap s
  have k := m a (le_refl _) (le_of_lt s)
  by_cases n : f a < 0
  · have j : x < b := by grind
    have z := sign x l j (by grind)
    obtain ⟨r,p,v,w,e⟩ := d x (by grind)
    obtain ⟨t,tp,t1,t2⟩ := smaller p (show 0 < b-x by grind)
    obtain ⟨u,up,i⟩ := keepsign (show 0 < -g x by grind) (le_refl _) zero_le_one w.neg
    obtain ⟨y,yp,yt,yu⟩ := smaller tp up
    have h1 := m (x+y) (by grind) (by grind)
    rw [e y (by grind) (by grind)] at h1
    have := mul_pos yp (i y (by grind) yu)
    grind
  grind

theorem secant (hc : CompleteUnit R) (c : Curve Z) (ap : 0 < a) (k : a < b)
    (h : ∀ x, a ≤ x → x < b → w*x ≤ 2*inertia Z (x*x)) :
    ((Z (b*b)).v-w*b)*(a*a) ≤ ((Z (a*a)).v-w*a)*(b*b) := by
  let u := ((Z (b*b)).v-w*b)*(b*b)⁻¹
  have bp : 0 < b := by grind
  have eq : u*(b*b)=(Z (b*b)).v-w*b := by
    have := congrArg (((Z (b*b)).v-w*b)*·) (Field.inv_mul_cancel (show b*b ≠ 0 by have := mul_pos bp bp; grind))
    unfold u; grind
  have d := ((squareDer c.diff).sub ((Der.const w).mul Der.id)).sub
    ((Der.const u).mul (Der.id.mul Der.id))
  have v := increasingSign hc d ap k (by
    intro x l t n
    have s := h x l t
    unfold inertia at s
    have xp : 0 < x := by grind
    apply (mul_lt_mul_iff_of_pos_left xp).mp
    grind) (by grind)
  have := mul_le_mul_of_nonneg_right v (le_of_lt (mul_pos bp bp))
  have := congrArg (·*(a*a)) eq
  grind

#print axioms secant
end InverseArm

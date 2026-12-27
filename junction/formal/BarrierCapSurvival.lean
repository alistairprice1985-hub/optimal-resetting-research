import PrismSeed
import ArborCertified
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Arbor YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
theorem kernelDiff (i : 0<x) (j : x<y) (p : 0<a) (q : 0<b)
    (r : a*(1-x*u)=u) (s : b*(1-y*v)=v) (t : v≤u) :
    b-a≤(y-x)*a*b := by
  have k := mul_le_mul_of_nonneg_right t (le_of_lt (mul_pos
    (show 0<1+x*a by have := mul_pos i p;grind)
    (show 0<1+y*b by have := mul_pos (lt_trans i j) q;grind)))
  have h := congrArg (fun z=>z*(1+y*b)) (show u*(1+x*a)=a by grind)
  have l := congrArg (fun z=>z*(1+x*a)) (show v*(1+y*b)=b by grind)
  grind

theorem survival (hc : CompleteUnit R) (o : Solution w₀ w₁ w₂ b c d e K m) :
    (∀ x,0<x → 0<m 0 x) ∧ ∀ x y,0<x → x<y →
       m 0 y-m 0 x ≤ (y-x)*m 0 x*m 0 y := by
  obtain ⟨u,v,w⟩ := o.1.floor
  obtain ⟨i,j,r,l,t⟩ := o.1.lengths
  have a := graph u i j r v w l t
  have b' := fromMean a hc o.1.expected
  have pos := fun x (hx : 0<x) => Arbor.positive b' hc a hx j
  refine ⟨pos,?_⟩
  intro x y px xy
  obtain ⟨z⟩ := a.family hc
  have g := z.renewal hc b'
  have py := lt_trans px xy
  refine kernelDiff px xy (pos _ px) (pos _ py) (g _ px) (g _ py) ?_
  apply (z.ladder hc 1 0 (by omega)).decreases hc px (le_of_lt xy)
  intro s h _
  have h' : 0< s := lt_trans px h
  have k : 0≤z.moment 1 s := ((z.series s h').nn hc h' 2).2.2.1 0 ⟨le_refl _,l⟩
  rw [Semiring.natCast_succ,Semiring.natCast_zero]
  grind

theorem ceiling (hc : CompleteUnit R) (o : Solution w₀ w₁ w₂ b c d e K m)
    (hk : 1≤K) (v : ∀ r,0<r → M≤m 0 r) : M≤4000*K := by
  obtain ⟨metric⟩ := Bridge.metric hc
  letI : Bridge.Euclidean R := metric
  obtain ⟨_,_,_,_,_,_,_,_,_,p⟩ := Prism.build hc o
  let A := (32000:R)⁻¹
  have j : 32000*A=1 := Field.mul_inv_cancel (by grind)
  have i : 0<A := by grind
  have k : 0<K := by grind
  have h := ((p.upperAt hc k i (by grind)).cap j).2
  unfold Witness.normalized Witness.resize at h
  rw [Semiring.pow_zero,Semiring.mul_one] at h
  have hh := mul_le_mul_of_nonneg_left h (le_of_lt k)
  have q := v _ (mul_pos (inv_pos_iff.mpr k) i)
  have e' : K*K⁻¹=1 := Field.mul_inv_cancel (by grind)
  rw [show K*(8*(A*(K⁻¹*m 0 (K⁻¹*A))))=8*(A*(K*K⁻¹)*m 0 (K⁻¹*A)) by grind,e'] at hh
  have := congrArg (fun t=>t*m 0 (K⁻¹*A)) j
  grind

theorem location (hc : CompleteUnit R) (o : Solution w₀ w₁ w₂ b c d e K m)
    (hk : 1≤K) (v : ∀ r,0<r → M≤m 0 r) (px : 0<x) (eq : m 0 x=M) : x<288 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p⟩ := Prism.build hc o
  obtain ⟨s,_,_,l,_,up⟩ := p.high hc hk
  apply Classical.byContradiction
  intro bad
  have h := (up x (by grind)).2.2
  have u := (o.2 1 0 (by omega)).interior (x:=x) (a:=1) (b:=x+1)
    zero_lt_one (by grind) (by grind) (by
      intro y hy _
      rw [eq]
      exact v y (by grind))
  rw [Semiring.natCast_succ,Semiring.natCast_zero] at u
  grind

theorem longBarrier (u : 0<x) (v : x<y) (w : y<z) (l : 0<M)
    (k : M≤4000*K) (h : 0<ε) (j : ε≤1) (r : (1+ε)*M≤a)
    (g : a-M≤(y-x)*M*a) : ε≤8000*K*z := by
  have p : 0<a := by have := mul_pos h l;grind
  have i := mul_nonneg (show 0≤1-ε by grind) (le_of_lt h)
  have sa := mul_le_mul_of_nonneg_left r (show 0≤2-ε by grind)
  have sb := mul_le_mul_of_nonneg_right i (le_of_lt l)
  have c := mul_le_mul_of_nonneg_right (show y-x≤z by grind) (le_of_lt (mul_pos l p))
  have d := mul_le_mul_of_nonneg_right k (le_of_lt (mul_pos (show 0<z by grind) p))
  apply (mul_le_mul_iff_of_pos_right p).mp
  grind
end BarrierCap

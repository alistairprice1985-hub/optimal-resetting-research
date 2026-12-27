import Factor
import Sharp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {q dq : Fn R} {e t x : R} {M : R → R}

/-- Horner construction for an affine coefficient. -/
theorem prepend {p dp f df : Fn R} (a b : R) (hp : Poly n p dp)
    (h : ∀ t r, f t r = a+t*b+r*p t r)
    (d : ∀ t r, df t r = p t r+r*dp t r) : Poly (n+1) f df := by
  rw [show f = _ from funext (fun t => funext (h t)),
      show df = _ from funext (fun t => funext (d t))]
  exact Poly.step a (fun _ => b) (Bdd.const b) hp

theorem power (e : R) (k : Nat) :
    ∃ d : Fn R, Poly (k+1) (fun _ r => e*r^k) d ∧
      ∀ t r, r*d t r = (k : R)*e*r^k := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, prepend e 0 Poly.zero ?_ ?_,?_⟩
    · intro t r; rw [Semiring.pow_zero]; grind
    · intros; grind
    · intro t r; rw [Semiring.natCast_zero]; grind
  | succ k ih =>
    obtain ⟨d,hp,hd⟩ := ih
    refine ⟨fun t r => e*r^k+r*d t r, prepend 0 0 hp ?_ ?_,?_⟩
    · intro t r; rw [Semiring.pow_succ]; grind
    · intros; rfl
    · intro t r; dsimp only; rw [Semiring.pow_succ, Semiring.natCast_succ, hd]; grind

theorem shifted (e : R) (k : Nat) :
    ∃ d : Fn R, Poly (k+1) (fun t r => e*(r^k-t)) d ∧
      ∀ t r, r*d t r = (k : R)*e*r^k := by
  cases k with
  | zero =>
    refine ⟨fun _ _ => 0, prepend e (-e) Poly.zero ?_ ?_,?_⟩
    · intro t r; rw [Semiring.pow_zero]; grind
    · intros; grind
    · intro t r; rw [Semiring.natCast_zero]; grind
  | succ k =>
    obtain ⟨d,hp,hd⟩ := power e k
    refine ⟨fun t r => e*r^k+r*d t r, prepend 0 (-e) hp ?_ ?_,?_⟩
    · intro t r; rw [Semiring.pow_succ]; grind
    · intros; rfl
    · intro t r; dsimp only; rw [Semiring.pow_succ, Semiring.natCast_succ, hd]; grind

theorem numerator (e : R) (hn : 1 ≤ n) :
    Poly (n+2) (fun t r => e*r*(r^n-t*(1+r)))
      (fun t r => e*(((n : R)+1)*r^n-t*(1+2*r))) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨d,hp,hd⟩ := shifted e k
    have hs : Poly (k+2) (fun t r => e*(r^(k+1)-t*(1+r)))
        (fun t r => e*(r^k-t)+r*d t r) := by
      apply prepend 0 (-e) hp
      · intro t r; rw [Semiring.pow_succ]; grind
      · intros; rfl
    apply prepend 0 0 hs
    · intros; grind
    · intro t r; rw [Semiring.pow_succ,Semiring.natCast_succ,hd]; grind

theorem logBound (hq : Poly m q dq) (h0 : 0 < q 0 0) :
    ∃ δ K : R, 0 < δ ∧ δ < 1 ∧ 0 < K ∧ ∀ t x, 0 ≤ t → t < δ → 0 ≤ x → x < δ →
      -K ≤ dq t x * (q t x)⁻¹ ∧ dq t x * (q t x)⁻¹ ≤ K := by
  obtain ⟨u,⟨U,hU,bu⟩,eu⟩ := separate hq
  obtain ⟨_,v,⟨V,hV,bv⟩,ev⟩ := (splitPoly hq).1
  obtain ⟨D,hD,bd⟩ := (bounded hq).2
  have hB : 0 < 2*(U+V) := by grind
  obtain ⟨δ,hδ,h1,h2⟩ := smaller (zero_lt_one (R:=R)) (mul_pos h0 (inv_pos_iff.mpr hB))
  have h3 := (lt_mul_inv_iff_mul_lt _ _ hB).mp h2
  let K := 2*D*(q 0 0)⁻¹
  have hk : 0 < K := mul_pos (by grind) (inv_pos_iff.mpr h0)
  have he : K*q 0 0 = 2*D := by
    have := Field.inv_mul_cancel (a:=q 0 0) (by grind)
    unfold K
    grind
  refine ⟨δ,K,hδ,h1,hk,?_⟩
  intro t x ht htd hx hxd
  have a := (bu 0 x (by grind) zero_le_one (by grind) (by grind)).1
  have b := (bv t x ht (by grind) (by grind) (by grind)).1
  have au := mul_le_mul_of_nonneg_left a hx
  have av := mul_le_mul_of_nonneg_left b ht
  have cu := mul_lt_mul_of_pos_right hxd hU
  have cv := mul_lt_mul_of_pos_right htd hV
  have hq2 : q 0 0 < 2*q t x := by
    have ad := eu x
    have ae := ev t x
    grind
  have hp : 0 < q t x := by grind
  have hg := mul_lt_mul_of_pos_left hq2 hk
  have hf := Field.inv_mul_cancel (a:=q t x) (by grind)
  obtain ⟨dl,du⟩ := bd t x ht (by grind) (by grind) (by grind)
  constructor
  · apply (le_mul_inv_iff_mul_le _ _ hp).mpr
    grind
  · apply (mul_le_mul_iff_of_pos_left hp).mp
    have hxq : q t x * (dq t x * (q t x)⁻¹) = dq t x := by
      calc
        _ = dq t x * ((q t x)⁻¹ * q t x) := by grind
        _ = _ := by rw [hf]; grind
    rw [hxq]
    grind

theorem atMin (hq : Poly m q dq) (model : Sharp.Model M (q t) e t n)
    (hmin : Sharp.Minimizes M x) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : 0 < x) (hx1 : x < 1) :
    ((n : R)+1)*x^n - t*(1+2*x) = x*(x^n-t*(1+x))*(dq t x * (q t x)⁻¹) := by
  have hp := numerator e model.order
  have hl : Minimum (fun t r => e*r*(r^n-t*(1+r))) q t x := by
    refine ⟨x,hx,?_⟩
    intro h a b
    have hy : 0 ≤ x+h := by grind
    have pos := mul_pos (model.pos x hmin.1) (model.pos (x+h) hy)
    have hM := mul_le_mul_of_nonneg_left (hmin.2 (x+h) hy)
        (show 0 ≤ q t x * q t (x+h) by grind)
    dsimp only
    rw [←model.eq x hmin.1, ←model.eq (x+h) hy]
    grind
  have hstat := stationary hp hq ht hu (by grind) (by grind) hl
  have hqx := model.pos x hmin.1
  have hqi := Field.inv_mul_cancel (a:=q t x) (by grind)
  have he := model.eps
  grind

/-- The relative asymptotic for every global minimizer. Apart from the objective
    identity and positivity data in Sharp.Model, only a Horner representation
    and q(0,0)>0 are needed. No stationarity or derivative bounds are assumed. -/
theorem asymptotic (hq : Poly m q dq) (h0 : 0 < q 0 0) (n : Nat)
    (u : R) (hu : 0 < u) :
    ∃ η : R, 0 < η ∧ ∀ t e x : R, ∀ M : R → R, 0 < t → t < η →
      Sharp.Model M (q t) e t n → Sharp.Minimizes M x →
      0 < x ∧ x < u ∧ -(u*t) ≤ ((n:R)+1)*x^n-t ∧ ((n:R)+1)*x^n-t ≤ u*t := by
  obtain ⟨δ,K,hδ,hδ1,hk,bound⟩ := logBound hq h0
  have hB : 0 < 2+2*K := by grind
  obtain ⟨d,hd,hdδ,hdu⟩ := smaller hδ (mul_pos hu (inv_pos_iff.mpr hB))
  have hd1 := (lt_mul_inv_iff_mul_lt _ _ hB).mp hdu
  have hdK := mul_pos hd hk
  have hp : 0 < d^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ k ih => rw [Semiring.pow_succ]; exact mul_pos ih hd
  have htwo : (0:R) < 2 := by grind
  obtain ⟨η,hη,hη1,hη2⟩ := smaller (mul_pos hδ (inv_pos_iff.mpr htwo))
      (mul_pos hp (inv_pos_iff.mpr htwo))
  have ha := (lt_mul_inv_iff_mul_lt _ _ htwo).mp hη1
  have hb := (lt_mul_inv_iff_mul_lt _ _ htwo).mp hη2
  refine ⟨η,hη,?_⟩
  intro t e x M ht hsmall model hmin
  have hs : 2*t < 1 := by grind
  have hdt : 2*t < d^n := by grind
  have hstat : ∀ y, Sharp.Minimizes M y → 0 < y → y < 1 →
      ∃ L, -K ≤ L ∧ L ≤ K ∧
      ((n:R)+1)*y^n - t*(1+2*y) = y*(y^n-t*(1+y))*L := by
    intro y hmy hy hy1
    have gap := (Sharp.localize model ht hs hmy).2.2
    have hty := mul_lt_mul_of_pos_left hy1 ht
    have hyδ : y < δ := by
      by_cases h : δ ≤ y
      · have pp := Sharp.powMono (x:=d) (y:=y) (by grind) (by grind) n
        grind
      grind
    obtain ⟨a,b⟩ := bound t y (by grind) (by grind) (by grind) hyδ
    exact ⟨_,a,b,atMin hq model hmy (by grind) (by grind) hy hy1⟩
  obtain ⟨hpos,hlt,hlo,hhi⟩ := Sharp.relativeError model ht hs hmin
    (K:=K) (d:=d) (u:=u) (by grind) (by grind) (by grind) hdt hstat
  exact ⟨hpos,by grind,hlo,hhi⟩

end Bridge
#print axioms Bridge.numerator
#print axioms Bridge.logBound
#print axioms Bridge.atMin
#print axioms Bridge.asymptotic

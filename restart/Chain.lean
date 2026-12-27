import Degree
import Bounds

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree
namespace Chain
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n : Nat} {q dq : Fn R}

/-- Ordinary local minimum of the ratio over nonnegative rates. -/
def Local (b q : Fn R) (t r : R) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ y : R, 0 ≤ y → r-ε < y → y < r+ε →
    b t r / q t r ≤ b t y / q t y

theorem near (hq : Poly n q dq) (h0 : q 0 0 ≠ 0) :
    ∃ δ : R, 0 < δ ∧ ∀ t x y, 0 ≤ t → t < δ → 0 ≤ x → x < δ →
      0 ≤ y → y < δ → 0 < q t x * q t y := by
  obtain ⟨u,⟨U,hU,bu⟩,eu⟩ := separate hq
  obtain ⟨_,v,⟨V,hV,bv⟩,ev⟩ := (splitPoly hq).1
  have hB : 0 < U+V := by grind
  have edge : ∃ z : R, 0 < z ∧ (q 0 0 = z ∨ q 0 0 = -z) := by
    by_cases h : 0 < q 0 0
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨-q 0 0, by grind, .inr (by grind)⟩
  obtain ⟨z,hz,sg⟩ := edge
  obtain ⟨δ,hδ,h1,h2⟩ := smaller (zero_lt_one (R:=R)) (mul_pos hz (inv_pos_iff.mpr hB))
  have h3 := (lt_mul_inv_iff_mul_lt _ _ hB).mp h2
  refine ⟨δ,hδ,?_⟩
  intro t x y ht htd hx hxd hy hyd
  have aux : ∀ r, 0 ≤ r → r < δ → q 0 0 - z < q t r ∧ q t r < q 0 0 + z := by
    intro r hr hrd
    obtain ⟨a,b⟩ := bu 0 r (by grind) zero_le_one (by grind) (by grind)
    obtain ⟨c,d⟩ := bv t r ht (by grind) (by grind) (by grind)
    have aa := mul_le_mul_of_nonneg_left a hr
    have bb := mul_le_mul_of_nonneg_left b hr
    have cc := mul_le_mul_of_nonneg_left c ht
    have dd := mul_le_mul_of_nonneg_left d ht
    have cu := mul_lt_mul_of_pos_right hrd hU
    have cv := mul_lt_mul_of_pos_right htd hV
    have ad := eu r
    have ae := ev t r
    grind
  have ax := aux x hx hxd
  have ay := aux y hy hyd
  cases sg with
  | inl e => exact mul_pos (by grind) (by grind)
  | inr e =>
    have k := mul_pos (show 0 < -q t x by grind) (show 0 < -q t y by grind)
    grind


theorem clear {a b x y c : R} (pos : 0 < x*y) (h : a/x ≤ b/y) :
    (a-c*x)*y ≤ (b-c*y)*x := by
  have nx : x ≠ 0 := by intro e; rw [e] at pos; grind
  have ny : y ≠ 0 := by intro e; rw [e] at pos; grind
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv] at h
  have k := mul_le_mul_of_nonneg_right h (show 0 ≤ x*y by grind)
  have l : a*x⁻¹*(x*y) = a*y := by
    calc
      _ = a*y*(x⁻¹*x) := by grind
      _ = _ := by rw [Field.inv_mul_cancel nx]; grind
  have u : b*y⁻¹*(x*y) = b*x := by
    calc
      _ = b*x*(y⁻¹*y) := by grind
      _ = _ := by rw [Field.inv_mul_cancel ny]; grind
  rw [l,u] at k
  grind

theorem useLocal {b : Fn R} {t r δ : R}
    (hr : 0 < r) (hd : r < δ)
    (pos : ∀ y, 0 ≤ y → y < δ → 0 < q t r * q t y) (hl : Local b q t r)
    (c : R) : Minimum (fun t r => b t r - c*q t r) q t r := by
  obtain ⟨ε,he,h⟩ := hl
  obtain ⟨k,hk,h1,h2⟩ := smaller he hr
  obtain ⟨d,h3,h4,h5⟩ := smaller hk (show 0 < δ-r by grind)
  refine ⟨d,h3,?_⟩
  intro x a u
  exact clear (pos (r+x) (by grind) (by grind)) (h (r+x) (by grind) (by grind) (by grind))

theorem ratios {b : Fn R} (hb : Fits (n+1) b) (hq : Fits (n+1) q)
    (hd : q 0 0 ≠ 0) (nc : ∃ r, b 0 r*q 0 0 ≠ b 0 0*q 0 r) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      Local b q t r → 2 ≤ n ∧ r^(n-1) ≤ K*t := by
  let c := b 0 0*(q 0 0)⁻¹
  have eq : c*q 0 0 = b 0 0 := by
    unfold c
    calc
      _ = b 0 0*((q 0 0)⁻¹*q 0 0) := by grind
      _ = _ := by rw [Field.inv_mul_cancel hd]; grind
  obtain ⟨dp,hp⟩ := hb.center hq c
  obtain ⟨dq,hq⟩ := hq
  have nz : ∃ r, b 0 r - c*q 0 r ≠ 0 := by
    obtain ⟨s,hs⟩ := nc
    refine ⟨s,?_⟩
    intro e
    apply hs
    calc
      _ = c*q 0 s*q 0 0 := by rw [show b 0 s = c*q 0 s by grind]
      _ = c*q 0 0*q 0 s := by grind
      _ = _ := by rw [eq]
  obtain ⟨d,K,hd1,hK,bd⟩ := Upper.uniform hp hq (by grind) nz hd
  obtain ⟨e,he,sg⟩ := near hq hd
  obtain ⟨δ,hδ,h1,h2⟩ := smaller hd1 he
  refine ⟨δ,K,hδ,hK,?_⟩
  intro t r ht htd hr hrd hmin
  apply bd t r ht (by grind) hr (by grind)
  apply useLocal hr (show r < e by grind) _ hmin
  intro y hy hyd
  exact sg t r y ht (by grind) (by grind) (by grind) hy hyd

/-- Finite state-count bound, starting from signed Leibniz expressions.
    H = -Q. With the usual signed permutation list ms, B and A are the
    weighted Cramer numerator and the determinant minus r times B.
    Nonconstancy is expressed by one unequal pair of cross-products.
    The conclusion rules out all such minima for N=1 and N=2. -/
theorem uniform (H : Mat R) (hH : ∀ j k, Good (H j k))
    (xs : List Nat) (nd : xs.Nodup)
    (ms : List (Term R)) (hm : ∀ m ∈ ms, valid xs m.1)
    (p : Nat → R → R) (hp : ∀ j, Good (p j)) (norm : normalized p xs)
    (hD : det H xs ms 0 0 ≠ 0)
    (nc : ∃ r, B H xs ms p 0 r*det H xs ms 0 0 ≠
      B H xs ms p 0 0*A H xs ms p 0 r) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      Local (B H xs ms p) (A H xs ms p) t r →
      3 ≤ xs.length ∧ r^(xs.length-2) ≤ K*t := by
  obtain ⟨hb,ha⟩ := degree H hH xs nd ms hm p hp norm
  have eq : A H xs ms p 0 0 = det H xs ms 0 0 := by unfold A; grind
  have hd : A H xs ms p 0 0 ≠ 0 := by rw [eq]; exact hD
  rw [←eq] at nc
  cases he : xs.length with
  | zero =>
    rw [he] at ha
    obtain ⟨_,hz⟩ := ha
    have vanish : ∀ f g : Fn R, Poly 0 f g → f 0 0 = 0 := by
      intro f g h
      cases h
      rfl
    exact False.elim (hd (vanish _ _ hz))
  | succ n =>
    rw [he] at hb ha
    obtain ⟨δ,K,hδ,hk,h⟩ := ratios hb ha hd nc
    refine ⟨δ,K,hδ,hk,?_⟩
    intro t r ht htd hr hrd hl
    obtain ⟨hn,u⟩ := h t r ht htd hr hrd hl
    rw [show n+1-2 = n-1 by omega]
    exact ⟨by omega,u⟩

#print axioms uniform
end Chain

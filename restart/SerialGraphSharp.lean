import SerialGraphKnots

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain Mixture
namespace SerialGraph
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def varying (xs ys : List R) := law (fun t => affine t xs ys)

variable {a r t : R} {xs ys : List R} {n : Nat}

theorem getMix (h : xs.length=ys.length) (u v : R) (j : Nat) :
    (mix u v xs ys).getD j 0 = u*xs.getD j 0 + v*ys.getD j 0 := by
  induction xs generalizing ys j with
  | nil =>
    cases ys with
    | nil => simp [List.getD,mix]; grind
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      change ((u*x+v*y)::mix u v xs ys).getD j 0 = _
      cases j with
      | zero => simp [List.getD]
      | succ j =>
        rw [List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ]
        exact ih (by simpa using h) j

theorem varyingValue (h : xs.length=ys.length) (i : Nat) (t : R) :
    varying xs ys i t =
      ((1+t)*2⁻¹)*xs.getD (i-1) 0 + ((1-t)*2⁻¹)*ys.getD (i-1) 0 :=
  getMix h _ _ _

theorem goodVarying (h : xs.length=ys.length) (i : Nat) :
    Good (varying xs ys i) := by
  let x := xs.getD (i-1) 0
  let y := ys.getD (i-1) 0
  refine ⟨(x+y)*2⁻¹,fun _ => (x-y)*2⁻¹,Bdd.const _,?_⟩
  intro t
  rw [varyingValue h]
  unfold x y
  grind

theorem affineMass (h : xs.length=ys.length)
    (s : ∀ t, -1 ≤ t → t ≤ 1 → (affine t xs ys).sum = 1) (t : R) :
    (affine t xs ys).sum = 1 := by
  have h1 := s 1 (by grind) (by grind)
  have h2 := s (-1) (by grind) (by grind)
  unfold affine at h1 h2 ⊢
  rw [mixSum _ _ h] at h1 h2 ⊢
  have iv := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
  have e1 : xs.sum=1 := by grind
  have e2 : ys.sum=1 := by grind
  rw [e1,e2]; grind

theorem affineBridge (ha : 0 < a) (lx : xs.length=n) (ly : ys.length=n)
    (ok : ∀ t, -1 ≤ t → t ≤ 1 →
      (∀ w ∈ affine t xs ys, 0 < w) ∧ (affine t xs ys).sum = 1) :
    Ready (graph a n) (states n) (varying xs ys) n ∧
    ∀ t, -1 ≤ t → t ≤ 1 → ∀ r, 0 ≤ r →
      mean (graph a n) (states n) (varying xs ys) t r = Upper.objective a xs ys t r := by
  let w := fun t => affine t xs ys
  have h := lx.trans ly.symm
  have len (t : R) : (w t).length = n := (mixLength _ _ h).trans lx
  have norm (t : R) : (w t).sum = 1 := affineMass h (fun t l u => (ok t l u).2) t
  refine ⟨⟨size n,nd n,goodGraph a n,goodVarying h,normal len norm,?_,?_⟩,?_⟩
  · intro t l u
    exact physical ha (len t) (ok t l u).1
  · intro t l u i hi
    exact positiveWeight (len t) (ok t l u).1 hi
  · intro t l u r hr
    exact meanEq ha hr len norm (ok t l u).1
      ((Upper.uniqueMean ha hr xs ys t _ (norm t) (ok t l u).1).mpr rfl)

/-- The N-2 sharp scaling is attained by a fixed N-state generator
with an affine, full-support law. All objectives are finite-chain means. -/
theorem instantaneous (hc : CompleteUnit R) (m : Nat) :
    let N := m+3
    ∃ (a : R) (xs ys : List R), 0 < a ∧ xs.length=N ∧ ys.length=N ∧
      Ready (graph a N) (states N) (varying xs ys) N ∧
      let f := mean (graph a N) (states N) (varying xs ys)
      (∀ t : R, -1 ≤ t → t ≤ 1 → f t 0=1) ∧
      (∀ t : R, -1 ≤ t → t ≤ 0 → ∀ r : R, 0 < r → f t 0 < f t r) ∧
      (∀ t : R, 0 < t → 2*t < 1 → ∃ r, Sharp.Minimizes (f t) r) ∧
      (∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t r : R,
        0 < t → t < δ → Sharp.Minimizes (f t) r →
        0 < r ∧ r < u ∧ -(u*t) ≤ ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ∧
        ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ≤ u*t) := by
  classical
  obtain ⟨a,xs,ys,ha,lx,ly,w,neg,pos,lim⟩ := Upper.sharp hc m
  obtain ⟨ok,eq⟩ := affineBridge ha lx ly
    (fun t l u => ⟨(w t l u).2.1,(w t l u).2.2.1⟩)
  refine ⟨a,xs,ys,ha,lx,ly,ok,?_,?_,?_,?_⟩
  · intro t l u
    rw [eq t l u 0 (by grind)]
    simp only [Upper.objective,if_true]
    exact (w t l u).2.2.2
  · intro t l u r hr
    have e := eq t l (by grind)
    rw [e 0 (by grind),e r (by grind)]
    exact neg t l u r hr
  · intro t ht h2
    obtain ⟨r,hr⟩ := pos t ht h2
    exact ⟨r,(minimizesEq (eq t (by grind) (by grind)) r).mpr hr⟩
  · intro u hu
    obtain ⟨δ,hδ,b⟩ := lim u hu
    obtain ⟨η,hη,h1,h2⟩ := smaller hδ (zero_lt_one (R:=R))
    refine ⟨η,hη,?_⟩
    intro t r ht he hmin
    exact b t r ht (by grind) ((minimizesEq (eq t (by grind) (by grind)) r).mp hmin)

#print axioms affineBridge
#print axioms instantaneous
end SerialGraph

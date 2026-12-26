import Transform
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Mixture
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def mix (u v : R) (xs ys : List R) :=
  List.zipWith (fun x y => u*x + v*y) xs ys

def affine (t : R) (xs ys : List R) :=
  mix ((1+t)*(2:R)⁻¹) ((1-t)*(2:R)⁻¹) xs ys

variable {xs ys : List R}

theorem mixLength (u v : R) (h : xs.length = ys.length) :
    (mix u v xs ys).length = xs.length := by simp [mix,h]

theorem mixSum (u v : R) (h : xs.length = ys.length) :
    (mix u v xs ys).sum = u*xs.sum + v*ys.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [mix]; grind
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      change ((u*x+v*y)::mix u v xs ys).sum = _
      rw [List.sum_cons,ih h',List.sum_cons,List.sum_cons]
      grind

theorem mixPos {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (hx : ∀ x ∈ xs, 0 < x) (hy : ∀ y ∈ ys, 0 < y) :
    ∀ w ∈ mix u v xs ys, 0 < w := by
  induction xs generalizing ys with
  | nil => simp [mix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mix]
    | cons y ys =>
      change ∀ w ∈ (u*x+v*y)::mix u v xs ys, 0 < w
      simp only [List.forall_mem_cons] at hx hy ⊢
      refine ⟨?_,ih hx.2 hy.2⟩
      have a := mul_nonneg hu (show 0 ≤ x by grind)
      have b := mul_nonneg hv (show 0 ≤ y by grind)
      by_cases h : 0 < u
      · have := mul_pos h hx.1
        grind
      · have := mul_pos (show 0 < v by grind) hy.1
        grind

theorem sameEmpty (u v : R) (h : xs.length = ys.length) :
    (mix u v xs ys).isEmpty = xs.isEmpty ∧ ys.isEmpty = xs.isEmpty := by
  cases xs <;> cases ys <;> simp_all [mix]

theorem laplaceMix (a r z u v : R) (h : xs.length = ys.length) :
    laplace a r z (mix u v xs ys) = u * laplace a r z xs + v * laplace a r z ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [mix,laplace]; grind
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      change laplace a r z ((u*x+v*y)::mix u v xs ys) = _
      obtain ⟨p,q⟩ := sameEmpty u v h'
      rw [laplace,laplace,laplace,p,q,ih h']
      split <;> grind

theorem seriesMix (a z u v : R) (h : xs.length = ys.length) :
    series a z (mix u v xs ys) = u * series a z xs + v * series a z ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [mix,series]; grind
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      change series a z ((u*x+v*y)::mix u v xs ys) = _
      obtain ⟨p,q⟩ := sameEmpty u v h'
      rw [series,series,series,p,q,ih h']
      split <;> grind

theorem affineOrders (m : Nat) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    0 < a ∧ ∃ xs ys : List R, xs.length=m+3 ∧ ys.length=m+3 ∧
      ∀ t : R, -1 ≤ t → t ≤ 1 →
        let u : R := t*((2:R)^m)⁻¹
        let ws := affine t xs ys
        ws.length=m+3 ∧ (∀ w ∈ ws, 0 < w) ∧ ws.sum = 1 ∧
          ∀ z, (2-z)*series a z ws = 2-(2-a)*z +
            e*(-2*(1-z)^(m+3)+(2-z)*z^m*(u*(1-z)^2)) := by
  obtain ⟨ha,xs,lx,px,sx,ex⟩ := allOrders m (1:R) (by grind) (by grind)
  obtain ⟨_,ys,ly,py,sy,ey⟩ := allOrders m (-1:R) (by grind) (by grind)
  have len : xs.length = ys.length := by grind
  refine ⟨ha,xs,ys,lx,ly,?_⟩
  intro t lo hi
  let u := (1+t)*(2:R)⁻¹
  let v := (1-t)*(2:R)⁻¹
  have iv := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
  have pos := invPos (show (0:R) < 2 by grind)
  have hu : 0 ≤ u := mul_nonneg (by grind) (by grind)
  have hv : 0 ≤ v := mul_nonneg (by grind) (by grind)
  have hs : u+v=1 := by unfold u v; grind
  have hd : u-v=t := by unfold u v; grind
  refine ⟨(mixLength u v len).trans lx, mixPos hu hv hs px py, ?_, ?_⟩
  · exact (mixSum u v len).trans (by rw [sx,sy]; grind)
  · intro z
    dsimp only [affine]
    rw [seriesMix _ _ _ _ len]
    have p := congrArg (fun x => u*x) (ex z)
    have q := congrArg (fun x => v*x) (ey z)
    dsimp only at p q
    grind

#print axioms laplaceMix
#print axioms affineOrders

/-- One affine family works on the entire control interval. -/
theorem affineObjective (m : Nat) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    0 < a ∧ ∃ xs ys : List R, xs.length=m+3 ∧ ys.length=m+3 ∧
      ∀ t : R, -1 ≤ t → t ≤ 1 →
      let ws := affine t xs ys
      ws.length=m+3 ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 ∧
      (∀ z : R, (2-z)*series a z ws = 2-(2-a)*z +
        e*(-2*(1-z)^(m+3)+(2-z)*z^m*((t*((2:R)^m)⁻¹)*(1-z)^2))) ∧
      ∀ r : R, 0 < r →
        let z := 2*(2+r)⁻¹
        let F := laplace a r z ws
        let A := (r+a)*(2+r)^(m+2)*F
        0 < F ∧ 0 < A ∧ (restartMean r F - 1)*A = e*r*(r^(m+1)-t*(1+r)) := by
  let e : R := ((16:R)^(m+2))⁻¹
  let a : R := 1+(-1:R)^(m+1)*e
  obtain ⟨ap,xs,ys,lx,ly,evs⟩ := affineOrders (R:=R) m
  refine ⟨ap,xs,ys,lx,ly,?_⟩
  intro t lo hi
  let ws := affine t xs ys
  obtain ⟨len,pos,norm,ev⟩ := evs t lo hi
  refine ⟨len,pos,norm,ev,?_⟩
  intro r hr
  let z := 2*(2+r)⁻¹
  have hz : (2+r)*z = 2 := by
    have iv := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
    unfold z; grind
  have zp : 0 < z := mul_pos (by grind) (invPos (by grind))
  change ws.length = m+3 at len
  have ne : ws ≠ [] := by intro h; rw [h] at len; simp at len
  have fp := laplacePos ap hr zp ne pos
  refine ⟨fp, coeffPos m ap hr fp, meanGap hr fp rfl ?_⟩
  have tu : t*((2:R)^m)⁻¹*2^m=t := by
    have tp := Field.inv_mul_cancel (show (2:R)^m ≠ 0 by have := twoPow (R:=R) m; grind)
    rw [Semiring.mul_assoc,tp,Semiring.mul_one]
  have h := transformGap m hz tu (ev z)
  rw [serialEval ap hr hz ws]
  rw [h]
  grind

#print axioms affineObjective
end Mixture

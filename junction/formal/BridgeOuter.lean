import BridgeAnalytic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {M : R} {m : Nat → R → R} {f : Map R}

def H (Z M : R) (df : Map R) : Map R :=
  fun z => real (Z^2*M⁻¹)*df (z*z)

structure Path (q : Model R) (df : Map R) (m : Nat → R → R) (n : Nat) (K : R) : Prop where
  smooth : ∀ z : C R, 0 < z.re → Analytic (n+3) (mean q) df (z*z)
  axis : ∀ b, 0 < b → real K*df (real (K*b))=real (-(m 1 b))

theorem chain (pm : 0 < M) (u d : C R) :
    Z^4*sqn (real 2*u*d) = 4*sqn u*M^2*sqn (real (Z^2*M⁻¹)*d) := by
  simp only [sqnMul,sqnReal]
  have h := Field.mul_inv_cancel (show M≠0 by grind)
  grind

theorem openHalf (hz : 0 < Z) (h : rad Z x y < Z^2) : 0 < x := by
  have z := (rect hz (show rad Z x y ≤ Z^2 by grind)).1
  have := sq_nonneg (a:=y)
  unfold rad at h
  have e : 0 ≤ x := by grind
  by_cases p : 0 < x
  · exact p
  have a : x=0 := by grind
  rw [a] at h
  grind

theorem Path.series (a : Path q f m n K) (hz : 0 < Z) (M : R) (h : rad Z x y < Z^2) :
    TaylorData (sq (H Z M f)) x y n := by
  have u := (a.smooth ⟨x,y⟩ (openHalf hz h)).regular
  exact ((Germ.const (real (Z^2*M⁻¹))).mul
    (u.comp (g:=fun z => z*z) (Germ.id.mul Germ.id))).taylor

theorem Path.realValue (a : Path q f m n K) (hk : 0 < K) (pm : 0 < M)
    (scale : Z^2=K*r) (px : 0 < x) (eq : x^2 = K*b) :
    M^2*sq (H Z M f) x 0 = (r*m 1 b)^2 := by
  have p := square px
  rw [eq] at p
  have pb : 0 < b := (mul_lt_mul_iff_of_pos_left hk).mp (by grind)
  have e : real x*real x = real (K*b) := by apply ext <;> simp <;> grind
  have v := congrArg sqn (a.axis b pb)
  rw [sqnMul,sqnReal,sqnReal] at v
  change M^2*sqn (real (Z^2*M⁻¹)*f (real x*real x)) = _
  rw [e,sqnMul,sqnReal,scale]
  have h := Field.mul_inv_cancel (show M≠0 by grind)
  grind

theorem Path.outer (a : Path q f m n K) (hk : 0 < K) (pm : 0 < M)
    (scale : Z^2=K*r) (hz : 0 < Z) (pr : 0 < r) (ref : Reference q (Z^2) M) :
    Outer (sq (H Z M f)) m n K Z M := by
  refine ⟨⟨fun _ _ => a.series hz M,?_⟩,?_,fun _ _ _ => normNN _ _ _ _,?_⟩
  · intro x px _
    refine ⟨1,(M^2)⁻¹*r^2,by grind,mul_pos (inv_pos_iff.mpr (square pm)) (square pr),?_⟩
    intro X b h _ e
    apply (mul_le_mul_iff_of_pos_left (square pm)).mp
    rw [a.realValue hk pm scale (by grind) e]
    have := Field.mul_inv_cancel (show M^2≠0 by have := square pm; grind)
    rw [←Semiring.mul_assoc,←Semiring.mul_assoc,this,Semiring.one_mul,Moments.pow_mul_base]
    exact le_refl _
  · intro x y px
    have u := (a.smooth ⟨x,y⟩ px).regular
    exact ((Germ.const (real (Z^2*M⁻¹))).mul
      (u.comp (g:=fun z => z*z) (Germ.id.mul Germ.id))).cont.here.squared
  intro x y px e
  let u : C R := ⟨x,y⟩
  let d := x*(4:R)⁻¹
  have dv : 4*d=x := by
    have := Field.mul_inv_cancel (show (4:R)≠0 by grind)
    unfold d
    grind
  have a1 := (a.smooth u px).diff.sqArg
  have l : ∀ i j, rad 0 i j ≤ d^2 →
      Germ 3 (fun z => mean q (z*z)) (u+C.mk i j) := by
    intro i j le
    have := (rect (show 0 < d by grind) le).1
    have t : 0 < (u+C.mk i j).re := by change 0 < x+i; grind
    exact (a.smooth _ t).diff.sqArg.germ.down
  obtain ⟨P,Q,h,v⟩ := a1.chart l
  refine ⟨d,_,_,P,Q,dv,h,?_,fun i j eq => ref.localBound hz px e dv eq⟩
  rw [v]
  exact chain pm u (f (u*u))

#print axioms Path.outer

end Bridge

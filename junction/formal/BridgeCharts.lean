import BridgeWronskian
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {M : R} {m : Nat → R → R}
variable {J dJ f g dg : Map R} {u : C R} {i j : Nat}

theorem clearChart (ht : 0 < t) (circle : rad 0 x y=(8*t)^2)
    (a : ∀ z, mag z < 90*t^2 → Analytic (n+3) g dg z)
    (b : ∀ z, mag z < 90*t^2 → sqn (g z)*A ≤ B) :
    ClearedChart t A B (sqn (g (C.mk x y*C.mk x y))) (sqn (dg (C.mk x y*C.mk x y))) := by
  let u := C.mk x y*C.mk x y
  have s : mag u < 90*t^2 := sqWithin ht (by rw [circle]; exact le_refl _)
  have h := a u s
  obtain ⟨P,Q,e,v⟩ := h.diff.chart (r:=t^2) (fun i j l =>
    (a _ (square_geometry ht circle l)).diff.germ.down)
  refine ⟨_,_,P,Q,e,?_,v.symm,b _ s,fun i j eq => b _ (square_geometry ht circle (by rw [eq]; exact le_refl _))⟩
  change sqn (g u)=sqn (g (u+real 0))
  rw [zeroAdd]

theorem Lift.bound (l : Lift q (Q q t i j) J dJ n t) (ref : Reference q (Z^2) M)
    (ht : 0 < t) (small : 16*t^2 ≤ Z^2) (split : Cut q t i j)
    (u : C R) (s : mag u < 90*t^2) :
    sqn (J u)*t^4 ≤ (2^64*36000*Z^2*90^(i+j)*M)^2 := by
  have p : Germ 3 (shift J u) (real 0) :=
    Germ.shifted (by rw [zeroAdd]; exact (l.regular u s).diff.germ.down)
  have e := p.cont.here
  have a : mag (u+C.mk 0 0) < 90*t^2 := by
    change mag (u+real 0) < _
    rw [zeroAdd]
    exact s
  have eq : Near (0:R) 0 (fun x y => u.im+y ≠ 0 →
      val (Re (shift J u)) (Im (shift J u)) x y =
        Q q t i j (u+C.mk x y)*mean q (u+C.mk x y)) :=
    Near.all (fun x y ne => l.eq _ (Or.inr ne))
  have b := ref.extend ht small split e.1 e.2 a eq
  change sqn (J (u+real 0))*t^4 ≤ _ at b
  rw [zeroAdd] at b
  exact b

theorem sqnSub (u v : C R) : sqn (u-v) ≤ 2*(sqn u+sqn v) := by
  have a := sq_nonneg (a:=u.re+v.re)
  have b := sq_nonneg (a:=u.im+v.im)
  unfold sqn
  simp only [subRe,subIm]
  grind

theorem wronskian (a b c d : C R) (pm : 0 < M) :
    M^2*sqn (real (Z^2*M⁻¹)*(a*d-b*c)) ≤
      2*Z^4*(sqn a*sqn d+sqn b*sqn c) := by
  have e := sqnSub (a*d) (b*c)
  rw [sqnMul,sqnMul] at e
  rw [sqnMul,sqnReal,←Semiring.mul_assoc,←Moments.pow_mul_base,
    show M*(Z^2*M⁻¹)=Z^2 by have := Field.mul_inv_cancel (show M≠0 by grind); grind]
  have := mul_le_mul_of_nonneg_left e (sq_nonneg (a:=Z^2))
  grind

theorem Lift.clearing (l : Lift q (Q q t i j) J dJ n t) (ref : Reference q (Z^2) M)
    (ht : 0 < t) (small : 16*t^2 ≤ Z^2) (split : Cut q t i j) (pm : 0 < M)
    (d : ∀ z, Analytic (n+3) (Q q t i j) dg z) (circle : rad 0 x y=(8*t)^2) :
    Clearing Z t M (sq (W Z M (Q q t i j) dg J dJ) x y) (i+j) := by
  refine ⟨_,_,_,_,clearChart ht circle (fun z _ => d z) ?_,
    clearChart ht circle l.regular (l.bound ref ht small split),wronskian _ _ _ _ pm⟩
  intro z p
  rw [Semiring.mul_one]
  exact ref.qSquare ht (le_of_lt p) _ _

#print axioms Lift.clearing

end Bridge

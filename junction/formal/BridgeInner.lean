import BridgeCharts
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

theorem traceScale {F G : Plane R} {h : R → R}
    (e : Trace K h F x) (hx : 0 < x) (p : rad 0 x 0 < (8*t)^2)
    (s : 0 < A) (b : ∀ X, 0 < X → rad 0 X 0 < (8*t)^2 → G X 0 ≤ A*F X 0) :
    Trace K h G x := by
  obtain ⟨v,c,q,d,w⟩ := e
  obtain ⟨z,k,r⟩ := (radCont 0).upper p
  obtain ⟨δ,l,r1,r2⟩ := smaller q k
  refine ⟨δ,A*c,l,mul_pos s d,?_⟩
  intro X a h1 h2 h3
  have g := b X (by grind) (r X 0 (by unfold Close; grind) (center k _))
  have h := mul_le_mul_of_nonneg_left (w X a h1 (by grind) h3) (le_of_lt s)
  rw [Semiring.mul_assoc]
  exact le_trans g h

theorem axisInside (ht : 0 < t) (s : 4*t ≤ Z) (px : 0 < x)
    (e : rad 0 x 0 < (8*t)^2) : rad Z x 0 < Z^2 := by
  unfold rad at *
  have p : x<8*t := by
    by_cases l : 8*t ≤ x
    · have := Count.product (show 0 ≤ 8*t by grind) (show 0 ≤ 8*t by grind) l l
      grind
    grind
  have := mul_pos px (show 0 < 2*Z-x by grind)
  grind

theorem eqEstimate (a b c : C R) (e : a=b*b*c) (u : mag b ≤ A) :
    sqn a ≤ A^4*sqn c := by
  have t : 0 ≤ sqn c := by unfold sqn; have := sq_nonneg (a:=c.re); have := sq_nonneg (a:=c.im); grind
  have l := mul_le_mul_of_nonneg_right (powWeak (magNN _) u 4) t
  rw [e,sqnMul,sqnMul,show sqn b=mag b^2 from (magSq _).symm]
  grind

theorem Lift.inner (l : Lift q (Q q t i j) J dJ n t) (ref : Reference q (Z^2) M)
    (a : Path q f m n K) (ht : 0 < t) (s : 4*t ≤ Z) (split : Cut q t i j) (pm : 0 < M)
    (out : Outer (sq (H Z M f)) m n K Z M) :
    ∃ G, Inner G (sq (H Z M f)) m n (i+j) K Z M t := by
  obtain ⟨dg,h⟩ := qEntire q t i j
  let g := Q q t i j
  let U := W Z M g dg J dJ
  have d := h (n+3)
  have germ : ∀ x y, rad 0 x y ≤ (8*t)^2 → Germ (n+3) U ⟨x,y⟩ :=
    fun _ _ h => l.germ d (sqWithin ht h) Z M
  have small : 16*t^2 ≤ Z^2 := by
    have := Count.product (show 0 ≤ 4*t by grind) (show 0 ≤ 4*t by grind) s s
    grind
  refine ⟨sq U,⟨fun x y p => (germ x y (le_of_lt p)).taylor,?_⟩,?_,
    fun _ _ e => l.clearing ref ht small split pm d e,?_⟩
  · intro x px e
    have z := out.series.link x px (axisInside ht s px e)
    apply traceScale z px e (Moments.power_pos (Moments.power_pos (show (0:R) < 90 by grind) (i+j)) 4)
    intro X p h
    have u := sqWithin ht (le_of_lt h)
    exact eqEstimate _ _ _ (l.eqW (u:=⟨X,0⟩) a d p u Z M) (ref.qbound ht (le_of_lt u) i j)
  · intro x y e
    exact (germ x y (by rw [e]; exact le_refl _)).cont.imp (fun _ h => h.squared)
  intro x y e
  obtain ⟨p,h⟩ := nearSmall ht e
  exact ref.comparison ht (l.eqW (u:=⟨x,y⟩) a d p (sqWithin ht h) Z M)

#print axioms Lift.inner

end Bridge

import CorrectSmall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Data before passage to a subsequence. Here b is the later contact,
not the junction coordinate.  B is 1/(ε^4 b_path m). -/
structure Frame (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  J : R → Jet R
  Z : R → Jet R
  T : R → Jet R
  Y : R → Jet R
  G : R → Jet R
  n : R
  l : Integral R n
  β : R → R
  K : R
  e : R
  H : R
  v : R
  B : R
  a : R
  b : R
  t : R
  u : R
  z : R
  d : R
  C : R
  ep : 0 < e
  hp : 0 < H
  vp : 0 < v
  bp : 0 < B
  tp : 0 < t
  root : b=t*t
  scale : b=e*z
  ratio : t*u=e
  contrast : K*e^8=1
  pic : Picture J Z T G Y a b (e*v) (e^4*B)
  growth : Bounds T G Y (e^4*B) b (e*H) C d (e^4)
  arm : OnArm l β Z K b

namespace Frame
variable (f : Frame R)

theorem upper : 0 < f.b := lt_of_le_of_lt f.pic.lo f.pic.lt

theorem up : 0 < f.u :=
  (mul_lt_mul_iff_of_pos_left f.tp).mp (by rw [f.ratio,Semiring.mul_zero]; exact f.ep)

theorem zp : 0 < f.z :=
  (mul_lt_mul_iff_of_pos_left f.ep).mp (by rw [←f.scale,Semiring.mul_zero]; exact f.upper)

theorem norm : f.K*(f.e^4)^2=1 := by rw [show (f.e^4)^2=f.e^8 by grind,f.contrast]

theorem neg (hc : CompleteUnit R) :
    ∀ x, 0 < x → x < f.b → (f.Z x).dd < 0 := by
  intro x l u
  obtain ⟨_,_,h⟩ := f.arm x (le_of_lt l) (le_of_lt u)
  exact h.strict hc f.pic.zc l

theorem localization (hc : CompleteUnit R) :
    f.z ≤ f.C*f.H ∧ f.d*f.v < f.C^2*f.H := by
  have g := f.pic.growth hc f.growth
  have a := g.location f.pic.contacts hc (f.neg hc)
  have b := g.prefactor f.pic.contacts hc (f.neg hc)
  have i := f.pic.lo
  have j := f.scale
  have k : pref f.T (f.e*f.v) 0=f.e*f.v := by
    have w : den f.T (f.e*f.v) 0*pref f.T (f.e*f.v) 0=f.e*f.v :=
      Correct.ratio (f.pic.dp 0 (le_refl _) (le_of_lt f.upper)).1
    rw [show den f.T (f.e*f.v) 0=1 by unfold den; rw [f.pic.t0]; grind] at w
    simpa only [Semiring.one_mul] using w
  rw [k] at b
  exact ⟨(mul_le_mul_iff_of_pos_left f.ep).mp (by grind),
    (mul_lt_mul_iff_of_pos_left f.ep).mp (by grind)⟩

def curvature := f.C^3*f.H^2

theorem cp : 0 ≤ f.curvature := by
  have p : 0 < f.C := by have := f.growth.cp; grind
  have := mul_pos (mul_pos p (mul_pos p p)) (mul_pos f.hp f.hp)
  unfold curvature; grind

theorem coercive (hc : CompleteUnit R) {δ : R} (j : 0 < δ) (k : δ ≤ f.u) :
    (δ^4)^3 ≤ 2112*f.curvature*f.e*(δ^4*(f.v*f.B)+f.curvature*f.e)^3 := by
  have p := mul_le_mul_of_nonneg_left k (le_of_lt f.tp)
  rw [f.ratio] at p
  apply extract f.ep f.contrast j f.cp (le_of_lt (mul_pos f.vp f.bp)) (bound4 f.ep j p f.tp f.root)
  have h := f.pic.growth hc f.growth
  have a : f.curvature*f.e^2=f.C^3*(f.e*f.H)^2 := by unfold curvature; grind
  have w := f.pic.contacts.coercive hc f.arm (mul_nonneg f.cp (sq_nonneg (a:=f.e)))
    (fun x l u => by rw [a]; exact h.floor l u)
  rw [f.pic.start,show f.e*f.v*(f.e^4*f.B)=f.e^5*(f.v*f.B) by grind] at w
  exact w

#print axioms localization
#print axioms coercive
end Frame
end Correct

import VaporTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
theorem vaporReal (w : R) (p : 0<a) (r : (B (real (-a))).im=0) (G : Map R) (q : 0<x) :
    B (real x)*real (w*(a+x)⁻¹)=real w*Witness.tail B G (-a) (real x)+
      real (w*(B (real (-a))).re*(a+x)⁻¹) := by
  have t := nonzero_sq (show real x≠real (-a) by intro h;have e : x= -a := congrArg C.re h;grind)
  have m : (real x-real (-a))*Witness.tail B G (-a) (real x)=B (real x)-B (real (-a)) := by
    rw [Witness.tail,if_pos t,Witness.divAlg t]
  have z : B (real x)=(real x-real (-a))*Witness.tail B G (-a) (real x)+ B (real (-a)) := by
    rw [m];apply Bridge.ext <;> simp <;> grind
  have l := Field.mul_inv_cancel (a:=a+x) (by grind)
  rw [z]
  apply Bridge.ext <;> simp only [addRe,addIm,subRe,subIm,mulRe,mulIm,realRe,realIm,r] <;> grind

theorem vaporWeight (hp : 0<δ) (l : a≤64*δ) (p : 0<a) (b : 0≤M) (u : 0≤w)
    (g : mag z≤2*M*(128*δ)⁻¹) : mag (real w*z)≤2*M*(w*(a+32*δ)⁻¹) := by
  rw [magMul,magReal u]
  apply le_trans (mul_le_mul_of_nonneg_left g u)
  have t : 0<128*δ := by grind
  have v : 0<a+32*δ := by grind
  have m : (128*δ)⁻¹≤(a+32*δ)⁻¹ := by
    apply (mul_le_mul_iff_of_pos_left v).mp
    rw [Field.mul_inv_cancel (by grind)]
    have h := mul_le_mul_of_nonneg_right (show a+32*δ≤128*δ by grind) (le_of_lt (inv_pos_iff.mpr t))
    rw [Field.mul_inv_cancel (by grind)] at h
    exact h
  have := mul_le_mul_of_nonneg_left m (mul_nonneg u (show 0≤2*M by grind))
  grind

theorem vaporOne (hc : CompleteUnit R) (hp : 0<δ) (l : a≤64*δ) (p : 0<a)
    (u : 0≤w) (g : ∀ z,mag z≤288*δ → ∀ j,Germ j B z)
    (b : ∀ z,mag z≤288*δ → mag (B z)≤M) (r : (B (real (-a))).im=0) :
    ∃ D : Map R, (∀ z,mag z≤48*δ → ∀ j,Germ j D z) ∧
      (∀ z,mag z≤48*δ → mag (D z)≤2*M*(w*(a+32*δ)⁻¹)) ∧
      ∀ x,0<x → B (real x)*real (w*(a+x)⁻¹)=D (real x)+real (w*(B (real (-a))).re*(a+x)⁻¹) := by
  have i : mag (real (-a))≤288*δ := by
    rw [show real (-a)=real 0-real a by apply Bridge.ext <;> simp <;> grind,Pole.magNeg,magReal (le_of_lt p)]
    grind
  have mn := le_trans (magNN _) (b _ i)
  obtain ⟨G,d,h⟩ := g _ i 4
  have j (z : C R) (hz : sqn (z-real (-a))≤(128*δ)^2) (k : Nat) :=
    vaporTail (-a) g d h (vaporWide p l hz) k
  have t : 0<128*δ := by grind
  have v := Witness.tailUniform (D:=2*M*(128*δ)⁻¹) hc t (fun z hz => j z hz 3)
    (fun z hz => b _ (vaporWide p l hz))
    (mul_nonneg (by grind) (le_of_lt (inv_pos_iff.mpr t)))
    (by rw [show 128*δ*(2*M*(128*δ)⁻¹)=2*M*(128*δ*(128*δ)⁻¹) by grind,Field.mul_inv_cancel (by grind)];grind)
  exact ⟨fun z => real w*Witness.tail B G (-a) z,
    fun z hz k => (Germ.const _).mul (j z (vaporNear p l hz) k),
    fun z hz => vaporWeight hp l p mn u (v z (vaporNear p l hz)),
    fun _ q => vaporReal w p r G q⟩
#print axioms vaporOne
end Prism.Backdrop

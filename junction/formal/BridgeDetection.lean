import BridgeEnvelope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {u : C R} {f : Map R} {L : R}
variable {m S : Nat → R → R}

structure Detection (f : Map R) (Z a B : R) (n : Nat) : Prop where
  scale : 0 < a ∧ a ≤ Z ∧ a ≤ 1
  analytic : ∀ z, Slit z → Germ (n+3) f z
  bounds : ∃ L : R, ∃ k p : Nat, 0 < L ∧ ((p+5*k:Nat):R) ≤ B ∧
    (∀ z : C R, a ≤ 4*z.re → mag z ≤ 2*Z → mag (f (z*z)) ≤ L*(1+mag z)^k) ∧
    ∃ u, 4*mag (u-real (a^2)) ≤ a^2 ∧ L^2 ≤ 2^p*sqn (f u)

theorem Detection.interior (h : Detection f Z a B n) (hc : CompleteUnit R)
    (hk : 0 < K) (pc : 0 < c)
    (eq : ∀ b, 0 < b → c*sqn (f (real (K*b))) ≤ (m 1 b)^2) :
    NearData m K Z a B n := by
  obtain ⟨pa,az,l⟩ := h.scale
  obtain ⟨L,k,p,e,g,b,u,s,q⟩ := h.bounds
  obtain ⟨w,v,pw,t,ne⟩ := rootNear hc pa s
  let r := Z-a*(4:R)⁻¹
  have d : Count.Disk Z a w v r := by
    refine ⟨pa,az,?_,ne⟩
    unfold r
    have := Field.mul_inv_cancel (show (4:R)≠0 by grind)
    grind
  let G : Map R := fun z => f (z*z)
  have y : ∀ x y, 0 < x → Germ (n+3) G ⟨x,y⟩ :=
    fun x y p => (h.analytic _ (slitSq (u:=⟨x,y⟩) p)).comp
      (g:=fun z => z*z) (Germ.id.mul Germ.id)
  have value : sq G w v=sqn (f u) := by rw [←sqnSq]; unfold G; rw [t]
  refine ⟨w,v,r,L^2*2^k,k,p+5*k,sq G,d,
    ⟨fun x z s => (y x z (diskRegion d (le_of_lt s)).1).taylor,?_⟩,
    ⟨?_,fun x z p => (y x z p).cont.here.squared⟩,?_,?_,g⟩
  · intro x px _
    refine ⟨1,c⁻¹,zero_lt_one,inv_pos_iff.mpr pc,?_⟩
    intro X b h _ v
    have pb : 0 < b := (mul_lt_mul_iff_of_pos_left hk).mp (by
      have := square (show 0 < X by grind)
      rw [←v]
      grind)
    change sqn (f (real X*real X)) ≤ _
    rw [show real X*real X=real (K*b) by apply ext <;> simp <;> grind]
    apply (mul_le_mul_iff_of_pos_left pc).mp
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
    exact eq b pb
  · intro x z s
    obtain ⟨px,v,t⟩ := diskRegion d (show rad Z x z ≤ r^2 by rw [s]; exact le_refl _)
    exact edgeEnvelope px e (b ⟨x,z⟩ v t)
  · rw [value]
    apply (mul_lt_mul_iff_of_pos_left (Moments.power_pos (show (0:R)<2 by grind) p)).mp
    rw [Semiring.mul_zero]
    exact lt_of_lt_of_le (square e) q
  rw [value]
  exact pointEnvelope d l q k

theorem weightedOne (S m : Nat → R → R) (x : R) :
    Count.weighted S m 1 x =
      S 0 x*(2*S 0 x*m 2 x+2*S 1 x*m 1 x) := by
  simp only [Count.weighted,Moments.convolution,Count.velocity,Moments.partialSum,
    Nat.sub_zero,Nat.sub_self,Semiring.natCast_add,Semiring.natCast_one,Semiring.natCast_zero]
  grind

theorem direct (eq : real c*f (real (K*x))=real (-(m 1 x))) :
    c^2*sqn (f (real (K*x))) ≤ (m 1 x)^2 := by
  have e := congrArg sqn eq
  rw [sqnMul,sqnReal,sqnReal] at e
  rw [e,show (-(m 1 x))^2=(m 1 x)^2 by grind]
  exact le_refl _

theorem auxiliary (p : 1 ≤ S 0 x)
    (eq : real c*f (real (K*x))=real (2*S 0 x*m 2 x+2*S 1 x*m 1 x)) :
    c^2*sqn (f (real (K*x))) ≤ (Count.weighted S m 1 x)^2 := by
  have e := congrArg sqn eq
  rw [sqnMul,sqnReal,sqnReal] at e
  rw [e,weightedOne,Moments.pow_mul_base]
  have v := powWeak (zero_le_one (R:=R)) p 2
  rw [Semiring.one_pow] at v
  exact (show ∀ d : R, d^2 ≤ (S 0 x)^2*d^2 from fun d => by
    have := mul_le_mul_of_nonneg_right v (sq_nonneg (a:=d)); grind) _

#print axioms Detection.interior

end Bridge

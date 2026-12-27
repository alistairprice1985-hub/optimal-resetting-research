import VaporFar
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
theorem NimbusGap (hp : 0<δ) (big : 400*δ≤a) (l : mag z≤288*δ) :
    0<mag (real a+z) ∧ a+32*δ≤6*mag (real a+z) := by
  have i := (coordinates z).1.1
  have j := (coordinates (real a+z)).1.2
  simp only [addRe,realRe] at j
  grind

theorem NimbusFactor (hp : 0<δ) (big : 400*δ≤a) (l : mag z≤288*δ) (nn : 0≤w) :
    mag (Pole.quot (real w) (real a+z)) ≤ 6*(w*(a+32*δ)⁻¹) := by
  obtain ⟨p,j⟩ := NimbusGap hp big l
  have i := Pole.magQuot p (real w)
  rw [magReal nn] at i
  have u := mul_le_mul_of_nonneg_left j (magNN (Pole.quot (real w) (real a+z)))
  have k : 0<a+32*δ := by grind
  apply (mul_le_mul_iff_of_pos_left k).mp
  rw [show (a+32*δ)*(6*(w*(a+32*δ)⁻¹))=6*w*((a+32*δ)*(a+32*δ)⁻¹) by grind,
    Field.mul_inv_cancel (by grind)]
  grind

theorem Pool.NimbusFar (p : Pool μ ω s K V) (hs : 0≤s) (hp : 0<δ)
    (big : ∀ i,400*δ≤μ i) (l : mag z≤288*δ) :
    (∀ j,Germ j (Pole.value μ (Pole.residues ω)) z) ∧
    mag (Pole.value μ (Pole.residues ω) z)≤6*(K⁻¹*(V (K⁻¹*(32*δ))).v) := by
  have t := p.regular (u:=z) (fun i => (NimbusGap hp (big i) l).1)
  refine ⟨fun j => (t.germs j).1,?_⟩
  rw [←Semiring.one_mul (mag _)]
  apply t.sum1.limit.bound zero_lt_one
  intro m
  rw [Semiring.one_mul]
  have e := Count.sum_mono (x:=fun i => mag (Pole.terms μ (Pole.residues ω) z i))
    (y:=fun i => 6*Pole.freq μ ω (32*δ) i) (n:=m)
    (fun i _ => NimbusFactor hp (big i) l (p.weigh hs i))
  rw [Count.sum_scale (Pole.freq μ ω (32*δ))] at e
  exact le_trans e (mul_le_mul_of_nonneg_left
    (partials (fun i => p.positive hs i (by grind)) (p.stopped hs (by grind : 0<32*δ)) m) (by grind))
#print axioms Pool.NimbusFar
theorem Pool.NimbusAxis (p : Pool μ ω s K V) (hp : 0<δ)
    (big : ∀ i,400*δ≤μ i) (xp : 0≤x) (l : x≤64*δ) :
    (Pole.value μ (Pole.residues ω) (real (-x))).im=0 := by
  have t : mag (real (-x))≤288*δ := by
    rw [show real (-x)=real 0-real x by apply Bridge.ext <;> simp <;> grind,Pole.magNeg,magReal xp]
    grind
  have h := p.regular (u:=real (-x)) (fun i => (NimbusGap hp (big i) t).1)
  let f := Pole.terms μ (Pole.residues ω) (real (-x))
  let v := Pole.value μ (Pole.residues ω) (real (-x))
  have z (n : Nat) : (total f n).im=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,addIm,ih]
      simp only [f,Pole.terms,Pole.quot,Pole.residues,realIm,addIm]
      grind
  have small (e : R) (ep : 0<e) : -e<v.im ∧ v.im<e := by
    obtain ⟨n,i⟩ := h.sum1.limit _ ep
    change mag (v-total f n)<e at i
    have q := (coordinates (v-total f n)).2
    rw [subIm,z] at q
    grind
  change v.im=0
  by_cases a : 0<v.im
  · have := small _ a;grind
  by_cases b : 0< -v.im
  · have := small _ b;grind
  grind
#print axioms Pool.NimbusAxis
end Prism.Backdrop

import BackdropTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
theorem Pool.weigh (p : Pool μ ω s K V) (hs : 0≤s) (i : Nat) : 0≤ω i := by
  have z := mul_nonneg (p.mid i) (show 0≤μ i+s by have := p.pos i;grind)
  unfold Pole.freq at z
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by have := p.pos i;grind),Semiring.mul_one] at z
  exact z

theorem vaporGap (hp : 0<δ) (big : 64*δ≤a) (l : mag z≤48*δ) :
    0<mag (real a+z) ∧ a+32*δ≤6*mag (real a+z) := by
  have i := (coordinates z).1.1
  have j := (coordinates (real a+z)).1.2
  simp only [addRe,realRe] at j
  grind

theorem vaporFactor (hp : 0<δ) (big : 64*δ≤a) (l : mag z≤48*δ) (nn : 0≤w) :
    mag (Pole.quot (real w) (real a+z)) ≤ 6*(w*(a+32*δ)⁻¹) := by
  obtain ⟨p,j⟩ := vaporGap hp big l
  have i := Pole.magQuot p (real w)
  rw [magReal nn] at i
  have u := mul_le_mul_of_nonneg_left j (magNN (Pole.quot (real w) (real a+z)))
  have k : 0<a+32*δ := by grind
  apply (mul_le_mul_iff_of_pos_left k).mp
  rw [show (a+32*δ)*(6*(w*(a+32*δ)⁻¹))=6*w*((a+32*δ)*(a+32*δ)⁻¹) by grind,
    Field.mul_inv_cancel (by grind)]
  grind

theorem Pool.vaporFar (p : Pool μ ω s K V) (hs : 0≤s) (hp : 0<δ)
    (big : ∀ i,64*δ≤μ i) (l : mag z≤48*δ) :
    (∀ j,Germ j (Pole.value μ (Pole.residues ω)) z) ∧
    mag (Pole.value μ (Pole.residues ω) z)≤6*(K⁻¹*(V (K⁻¹*(32*δ))).v) := by
  have t := p.regular (u:=z) (fun i => (vaporGap hp (big i) l).1)
  refine ⟨fun j => (t.germs j).1,?_⟩
  rw [←Semiring.one_mul (mag _)]
  apply t.sum1.limit.bound zero_lt_one
  intro m
  rw [Semiring.one_mul]
  have e := Count.sum_mono (x:=fun i => mag (Pole.terms μ (Pole.residues ω) z i))
    (y:=fun i => 6*Pole.freq μ ω (32*δ) i) (n:=m)
    (fun i _ => vaporFactor hp (big i) l (p.weigh hs i))
  rw [Count.sum_scale (Pole.freq μ ω (32*δ))] at e
  exact le_trans e (mul_le_mul_of_nonneg_left
    (partials (fun i => p.positive hs i (by grind)) (p.stopped hs (by grind : 0<32*δ)) m) (by grind))
#print axioms Pool.vaporFar
end Prism.Backdrop

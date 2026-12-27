import MeshBlocks
import PrismAdmittance
import PrismReference
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

theorem zeroSeries {v : Nat → R} (h : ∀ i, v i=0) : High.Sum v 0 := by
  have e (m : Nat) : partialSum v m=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [partialSum,ih,h]; grind
  exact ⟨fun i => by rw [e]; exact le_refl _,fun _ q => q 0⟩

theorem ghost (p : Short.RI.Segment (fun _ => 1) 1 K)
    (z : ∀ t, 0<t → (U t).v=0) (hr : 0<r) (n : Nat) :
    Modal K r n U (Bridge.Pole.arm p.poles (fun _ => 0) (K*r) (High.zeroJ R)) := by
  have l := le_of_lt (mul_pos p.bound hr)
  have m : ∀ i j, i≤j → p.poles i≤p.poles j := fun _ _ h => p.polesMono h
  have d (t : R) (i : Nat) : Bridge.Pole.freq p.poles (fun _ => 0) t i=0 := by
    unfold Bridge.Pole.freq; grind
  have h : High.Mixture (K*r) p.poles (Bridge.Pole.freq p.poles (fun _ => 0) (K*r))
      (High.zeroJ R) := by
    refine ⟨p.polesPos,fun i => by rw [d]; exact le_refl _,zeroSeries (d _),?_,0,?_,?_⟩
    · rw [show -(High.zeroJ R).d=0 by unfold High.zeroJ; dsimp; grind]
      exact zeroSeries (by intro i; rw [d]; grind)
    · unfold High.zeroJ; dsimp; grind
    exact zeroSeries (by intro i; rw [d]; grind)
  refine ⟨Bridge.Pole.build p.complete l h m p.escape,
    ⟨_,Bridge.Pole.makeTails p.complete l h m p.escape _⟩,?_,?_⟩
  · intro t ht
    rw [z _ ht,Semiring.mul_zero]
    exact Bridge.Pole.realSum (w:=fun _ => 0) p.polesPos (le_of_lt (mul_pos p.bound ht))
      (fun i => by rw [d]; exact le_refl _) (zeroSeries (d _))
  rw [z _ hr,Semiring.mul_zero]
  rfl

theorem unitCover (p : Short.RI.Segment (fun _ => 1) 1 K) (k : Nat) :
    Cells.Cover p.poles k := by
  have a := p.bounded (p.mode 0)
  rw [p.modeEnergy,p.modeNorm,Semiring.mul_one,Semiring.one_mul] at a
  have t := p.massBounds.2
  rw [Semiring.one_mul] at t
  have z := mul_le_mul_of_nonneg_left (le_trans a t) (le_of_lt (p.polesPos 0))
  rw [p.poleTau] at z
  have v : 1≤p.poles 0 := (mul_le_mul_iff_of_pos_right p.bound).mp
    (by rw [Semiring.one_mul]; exact z)
  have y := High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le k)
  rw [Semiring.pow_zero] at y
  exact p.spectralCover (by grind) (Or.inl y)

theorem Load.select (p : Load L K ρ U) (hc : CompleteUnit R) (hk : 1≤K) (hr : 0<r)
    (n : Nat) (l : Arbor.Allowed L K k) (a : 1024000*s=1) :
    ∃ x, Modal K r n U x ∧ (Short.RI.Cells.Cover x.μ k ∨ Arbor.Mode L (K⁻¹*s) ρ) := by
  rcases p.actual _ hr with ⟨z,_⟩|⟨d,q,_⟩
  · have y : ∀ t, 0<t → (U t).v=0 := by
      intro t ht
      rcases p.actual _ ht with ⟨_,h⟩|⟨g,_,_⟩
      · rw [h]; rfl
      have := g.len; grind
    have g : Short.RI.Segment (fun _ => 1) 1 K :=
      ⟨hc,zero_lt_one,⟨regularC 1,fun _ _ => le_refl _⟩,fun _ _ => hk⟩
    exact ⟨_,ghost g y hr n,Or.inl (unitCover g k)⟩
  have m := le_of_lt (mul_pos d.bound hr)
  refine ⟨q.bridgeArm (K*r),⟨q.bridgeModes m,q.bridgeTails m (n+3),?_,?_⟩,?_⟩
  · intro t ht
    rw [q.onReal _ (le_of_lt ht),p.agrees q ht]
  · rw [p.agrees q hr]
    change K⁻¹*q.model.rho (K⁻¹*(K*r))=K⁻¹*q.model.rho r
    rw [←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul]
  by_cases h : d.poles 0≤s
  · exact Or.inr (d.firstMode h)
  exact Or.inl (d.spectralCover (by grind) l)

variable {w₁ w₂ : R → R}
theorem resolve (hc : CompleteUnit R) (hk : 1≤K) (ha : 12800≤A) (hd : 1+(k:R)≤D) (p : Load d K w₁ U) (q : Load e K w₂ V) (hr : 0<r) (n : Nat) (l : Allowed d K k) (l' : Allowed e K k) (s : 1024000*t=1) (h : 32000*y=1) : ∃ x z, Modal K r n U x ∧ Modal K r n V z ∧ ((∀ q : Model R,q.x=x → q.y=z → Blocks q A D) ∨ Mode d (K⁻¹*y) w₁ ∨ (¬Mode d (K⁻¹*y) w₁ ∧ Mode e (K⁻¹*t) w₂)) := by
  obtain ⟨x,a,c⟩ := p.select hc hk hr n l s
  obtain ⟨z,b,j⟩ := q.select hc hk hr n l' s
  refine ⟨x,z,a,b,?_⟩
  by_cases u : Mode d (K⁻¹*y) w₁
  · exact Or.inr (Or.inl u)
  have m : Cells.Cover x.μ k := by
    rcases c with k|v
    · exact k
    exact False.elim (u (v.up (mul_le_mul_of_nonneg_left (by grind) (le_of_lt (inv_pos_iff.mpr (by grind : 0<K))))))
  rcases j with w|w
  · left
    intro q u v
    apply Cells.Cover.blocks (k:=k) _ _ ha hd
    · rw [u]; exact m
    rw [v]; exact w
  exact Or.inr (Or.inr ⟨u,w⟩)
#print axioms resolve
end Prism

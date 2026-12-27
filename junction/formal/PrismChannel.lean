import PrismTwice
import PrismAdmittance
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

structure Channel (ρ : R → R) (L K : R) (U : R → Jet R) (f : Map R) : Prop where
  realAxis : ∀ t,0<t → f (real t)=real (K⁻¹*(U (K⁻¹*t)).v)
  regular : Twice Slit f
  size : ∀ z : C R,1≤65536*z.re →
    z.re^2*mag (f (z*z))≤9*(1+(mag z)^2)

  fast : ∀ s,1024000*s=1 → ¬Mode L (K⁻¹*(32*s)) ρ →
    (∀ n,Witness.Shape f s n) ∧ ∀ z,mag z≤13*s → mag (f z)≤720

theorem channel (p : Load L K ρ U) (k : 0<K) : ∃ f,Channel ρ L K U f := by
  have i := inv_pos_iff.mpr k
  rcases p.actual 1 zero_lt_one with ⟨l,_⟩|⟨v,q,_⟩
  · refine ⟨fun _ => real 0,?_,Twice.const _,?_,fun _ _ _ => ⟨fun _ => Witness.shapeEntire (Bridge.Entire.const _),fun z _ => by rw [magReal (le_refl _)]; grind⟩⟩
    · intro t ht
      rcases p.actual _ (mul_pos i ht) with ⟨_,g⟩|⟨a,_,_⟩
      · rw [g]; unfold High.zeroJ; dsimp; grind
      have := a.len; grind
    intro z _
    rw [magReal (le_refl _)]
    have := sq_nonneg (a:=mag z)
    grind
  refine ⟨(q.bridgeArm 0).response,?_,?_,?_,?_⟩
  · intro t ht
    rw [q.bridgeReal _ (le_of_lt ht),p.agrees q (mul_pos i ht)]
  · apply poleTwice (μ:=v.poles) (ξ:=Pole.residues v.weight)
    intro z sz
    have a := q.mixture (le_refl 0)
    have b := Pole.baseRegular (w:=v.weight) v.complete (le_refl 0) a (fun _ _ e => v.polesMono e)
    obtain ⟨_,h⟩ := Pole.gapAway a.pole (fun _ _ e => v.polesMono e) v.escape (Pole.gapSlit a.pole sz)
    exact b.transfer h
  · intro z h
    let r := 1+(mag z)^2
    have a := sq_nonneg (a:=mag z)
    have y : 1≤r := by unfold r; grind
    have w : 0<r := by grind
    have b := (q.bridgeModes (le_of_lt w)).half w z (by grind) (by grind)
    have u : (q.bridgeArm r).jet.v=K⁻¹*(U (K⁻¹*r)).v := by
      rw [p.agrees q (mul_pos i w)]; rfl
    rw [u] at b
    have c := (p.cap k w).2
    have d := mul_le_mul_of_nonneg_right y (sq_nonneg (a:=K⁻¹*(U (K⁻¹*r)).v))
    have e := sq_le (b:=(1:R)) zero_le_one
      (show (K⁻¹*(U (K⁻¹*r)).v)^2≤1^2 by grind)
    exact le_trans b (by have := mul_le_mul_of_nonneg_left e (show 0≤9*r by grind); grind)

  intro s cut gap
  have w : 0<32*s := by grind
  have a : 32*s≤v.poles 0 := by
    by_cases e : v.poles 0≤32*s
    · exact False.elim (gap (v.firstMode e))
    grind
  have p₁ (n : Nat) : Witness.Fast (q.bridgeArm (32*s)) s n := by
    refine ⟨fun j => le_trans a (v.polesMono (Nat.zero_le j)),q.bridgeModes (le_of_lt w),
      q.bridgeTails (le_of_lt w) _,?_⟩
    have g := (p.cap k w).2
    rw [p.agrees q (mul_pos i w)] at g
    exact g
  exact ⟨fun n => (p₁ n).shape v.complete (by grind),fun _ e => (p₁ 0).bound cut e⟩

#print axioms channel

theorem Channel.bound (p : Channel ρ L K U f₀) (y : 2^80≤A)
    (i : 1≤65536*z₀.re) (l : 1+2*mag (z₀*z₀)≤A^2) :
    Witness.Size A 3 1 (f₀ (z₀*z₀)) := by
  have h := p.size z₀ i
  have a := DiskProof.powWeak (zero_le_one (R:=R)) i 2
  have b := mul_le_mul_of_nonneg_right a (magNN (f₀ (z₀*z₀)))
  have t := mul_le_mul_of_nonneg_left y (sq_nonneg (a:=A))
  have := High.pow_mono (show 1≤A by grind) (show 0≤2 by omega)
  rw [magMul] at l
  unfold Witness.Size
  grind


end Prism

import BackdropTail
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

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}

theorem tailsLe (α : Nat → R) (p : ∀ i,0≤α i) (n k : Nat) :
    Moments.partialSum (skip α n) k≤Moments.partialSum α (n+k) := by
  have e : Moments.partialSum α (n+k)=Moments.partialSum α n+Moments.partialSum (skip α n) k := by
    induction k with
    | zero => rw [Nat.add_zero,show Moments.partialSum (skip α n) 0=0 by rfl]; grind
    | succ k ih => rw [←Nat.add_assoc,Moments.partialSum,ih,Moments.partialSum]
                   unfold skip; grind
  have := Count.sum_nn (n:=n) (x:=α) (fun i _ => p i)
  rw [e]; grind

theorem Pool.fast (p : Pool μ ω s K U) (hs : 1024000*s=1) (h : 0<K)
    (l : ∀ i,32*s≤skip μ n i) : Channel (skip μ n) (skip ω n) s K (reduced μ ω K U n) := by
  have v := p.rest (by grind) h n
  exact ⟨v.mono,v.escapes,l,v.pos,v.mid,v.base,v.axis⟩

theorem Pool.cap (p : Pool μ ω s K U) (b : Load L K ρ U) (hs : 1024000*s=1)
    (h : 0<K) (l : ∀ i,32*s≤skip μ n i) (j : mag u≤13*s) :
    mag (Pole.value (skip μ n) (Pole.residues (skip ω n)) u)≤720 := by
  have t : 0<32*s := by grind
  have a := (p.fast hs h l).onWindow (windowSmall (t:=1) (le_refl _) hs j)
  have q := (b.cap h t).2
  have y : K⁻¹*(U (K⁻¹*(32*s))).v≤180 := by
    apply sq_le (by grind)
    have v := mul_le_mul_of_nonneg_left q (show (0:R)≤32000 by grind)
    rw [←Semiring.mul_assoc,show 32000*(32*s)=1 by grind] at v
    grind
  let β := Pole.freq μ ω (32*s)
  have g (i : Nat) : 0≤β i := p.positive (by grind) i (le_of_lt t)
  have m (k : Nat) : Moments.partialSum (skip β n) k≤180 := by
    have d := partials g (p.stopped (by grind) t) (n+k)
    rw [realRe] at d
    exact le_trans (tailsLe _ g _ _) (le_trans d y)
  rw [←Semiring.one_mul (mag _)]
  apply a.sum1.limit.bound zero_lt_one
  intro k
  have e : Moments.partialSum
      (fun i => mag (Pole.terms (skip μ n) (Pole.residues (skip ω n)) u i)) k ≤
      Moments.partialSum (fun i => 4*skip β n i) k := by
    apply Count.sum_mono
    intro i _
    have f := a.pos i
    have x := l i
    have r := (magShift (show 0≤skip μ n i by grind) u).1
    have d : skip μ n i+32*s ≤4*mag (real (skip μ n i)+u) := by grind
    have z : 0≤skip β n i := g _
    apply (mul_le_mul_iff_of_pos_right f).mp
    rw [←magMul,show Pole.terms (skip μ n) (Pole.residues (skip ω n)) u i*
        (real (skip μ n i)+u)=real ((skip μ n i+32*s)*skip β n i) by
          exact (Pole.times f _).trans (Pole.residueEq p.pos (le_of_lt t) ω (n+i)),
      magReal (mul_nonneg (by grind) z)]
    have := mul_le_mul_of_nonneg_right d z
    grind
  rw [Count.sum_scale] at e
  have := m k; grind
#print axioms Pool.cap
end Backdrop
end Prism

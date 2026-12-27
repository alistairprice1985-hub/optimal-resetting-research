import TaperRing
import CorrectCompact
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Correct
theorem tiny (hc : CompleteUnit R) : ∃ p : Nat → R, (∀ i,0<p i) ∧ Lim p 0 := by
  let f (i : Nat) := ((i:R)+1)⁻¹
  have pos (i : Nat) : 0<(i:R)+1 := by have := cast_nn (R:=R) i;grind
  have hp (i : Nat) : 0<f i := inv_pos_iff.mpr (pos i)
  refine ⟨f,hp,?_⟩
  intro d hd
  obtain ⟨n,h,_⟩ := DiskProof.stepCount hc hd zero_lt_one
  refine ⟨n,?_⟩
  intro i k
  have l : (n:R)≤(i:R) := by
    induction k with
    | refl => exact le_refl _
    | step k ih => rw [Semiring.natCast_succ];grind
  have : f i<d := by
    apply (mul_lt_mul_iff_of_pos_left (pos i)).mp
    unfold f
    rw [Field.mul_inv_cancel (show (i:R)+1≠0 by have := pos i;grind)]
    have := mul_le_mul_of_nonneg_right l (le_of_lt hd)
    grind
  have := hp i
  unfold DiskProof.Close;grind

theorem extract (hc : CompleteUnit R) (h : 0≤H) (k : ∀ i,norm (p i)≤H) :
    ∃ a σ,Cofinal σ ∧ Lim (fun i => p (σ i)) a := by
  obtain ⟨e,j,l⟩:=tiny hc
  have r (i : Nat) : 0≤p i+H ∧ p i+H≤2*H+1 := by
    have := normSides (p i)
    have := k i
    grind
  obtain ⟨v,σ,c,t⟩:=Correct.compact hc j l (fun i => (r i).1)
    (show 0<2*H+1 by grind) (Late.all (fun i => (r i).2))
  exact ⟨v-H,σ,c,(t.sub (Lim.const H)).congr (by intro i;grind) rfl⟩

theorem limitNorm (j : Lim p x) : Lim (fun i => norm (p i)) (norm x) := by
  intro d hd
  apply (j d hd).imp
  intro i h
  unfold DiskProof.Close at *
  dsimp only
  have t := normSides (p i)
  have e := normSides x
  by_cases a : 0≤p i
  · rw [normPos a]
    by_cases b : 0≤x
    · rw [normPos b];grind
    rw [normNeg (by grind : x≤0)];grind
  rw [normNeg (by grind : p i≤0)]
  by_cases b : 0≤x
  · rw [normPos b];grind
  rw [normNeg (by grind : x≤0)];grind

theorem limitEq (j : Lim p x) (k : Lim l y) (h : ∀ i,p i=l i) : x=y := by
  have := j.le k (Late.all (fun i => by rw [h i];exact le_refl _))
  have := k.le j (Late.all (fun i => by rw [h i];exact le_refl _))
  grind

end Optical.Taper

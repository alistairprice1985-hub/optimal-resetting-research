import TaperIndex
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

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R} {E₀ : R → R}

open Short (Well)
def Ceil (hc : CompleteUnit R) (K L₁ L₂ A : R) :=
  ∀ (w v z : R → R) (a c : R) (g : Medium w v z a c L₁ L₂ K),
    StationaryCount g hc (10^81*A) ∧
    ∀ l : List R,l.Nodup → (∀ x,x∈l → Well (physicalMean g hc) x) →
      (l.length:R)^4≤10^81*A

theorem scoreOne (kp : 1≤K) (u : R) (k : Nat) : 1≤score K u k := by
  have :=mul_nonneg (mul_nonneg (show 0≤K by grind) (sq_nonneg (a:=u)))
    (sq_nonneg (a:=1+(k:R)))
  unfold score;grind

theorem simpleCeil (kp : 1≤K) (k : Nat) :
    budget K (k+1)≤10^81*score K 1 k := by
  have a:=cast_nn (R:=R) k
  have p : 0≤K := by grind
  have :=mul_nonneg p a
  have :=mul_nonneg p (sq_nonneg (a:=(k:R)))
  unfold score budget
  rw [Semiring.natCast_succ,Semiring.one_pow]
  grind

theorem shrinkCeil (kp : 1≤K) (u : R) :
    compactBudget K u≤10^81*score K u 0 := by
  have :=mul_nonneg (show 0≤K by grind) (sq_nonneg (a:=u))
  unfold score compactBudget
  rw [Semiring.natCast_zero]
  grind

theorem countsLength {n : R} (h : Counts S n) (l : qs.Nodup) (p : ∀ x∈qs,S x)
    (i : 1≤A) (j : n≤10^81*A) : (qs.length:R)^4≤10^81*A := by
  have v:=h _ l p
  by_cases z : qs.length≤1
  · have t:=natCast_le_natCast_of_le (R:=R) _ _ z
    rw [Semiring.natCast_one] at t
    have r:=DiskProof.powWeak (cast_nn _) t 4
    rw [Semiring.one_pow] at r
    grind
  have t : qs.length≤required qs := by
    unfold required
    split <;> omega
  exact le_trans (DiskProof.powWeak (cast_nn _) (natCast_le_natCast_of_le _ _ t) 4)
    (le_trans v j)

theorem ceiling (hc : CompleteUnit R) (kp : 1≤K) (ix : Index K L₁ L₂ u k) :
    Ceil hc K L₁ L₂ (score K u k) := by
  intro w v z b c g
  have bound : ∃ B,B≤10^81*score K u k ∧ StationaryCount g hc B ∧
      Report (physicalMean g hc) B := by
    rcases ix.modes with ⟨rfl,e⟩ | ⟨rfl,_,_,_,f⟩
    · have p : L₁≤u ∨ L₂≤u:=by grind
      exact ⟨_,shrinkCeil kp u,short hc g p ix.cap,(canonical hc g).small _ p ix.cap⟩
    have h:=allow f
    exact ⟨_,simpleCeil kp k,oneSide hc g h,(canonical hc g).side _ h⟩
  obtain ⟨B,j,h,t⟩:=bound
  exact ⟨fun _ _ _ r => le_trans (h _ _ _ r) j,
    fun _ l p => countsLength t.wells l p (scoreOne kp u k) j⟩
#print axioms ceiling

end Optical.Taper

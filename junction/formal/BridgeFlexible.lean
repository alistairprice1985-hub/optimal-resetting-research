import BridgeBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Count Moments
variable {m g : Nat → R → R} {x u : Nat → R} {h L : R}

theorem middleFlex (pa : 0 < a) (ha : 1 ≤ A^2*a) (hz : a ≤ Z)
    (hA : 1 ≤ A^2) (hd : 1 ≤ D) (band : Band x n a Z)
    (je : Jensen x n Z (A^2)) (pay : Pay x n a (121*(A^2*D))) :
    (n:R)^2 ≤ 400000*(A^3)^2*Z*D := by
  have b := Count.one hA hd
  have v := Count.high pa hz band hA je
  obtain ⟨f,costs,l⟩ := pay
  have st := weights (le_of_lt pa) (show 0 < 121*(A^2*D) by grind)
    (fun i hi => ⟨lt_of_lt_of_le pa (band i hi).1,(l i hi).2⟩) v costs
  have k := mul_le_mul_of_nonneg_right ha (sq_nonneg (a:=(n:R)))
  have q := mul_le_mul_of_nonneg_left st (sq_nonneg (a:=A))
  have t := mul_nonneg (sq_nonneg (a:=A^3))
    (mul_nonneg (show 0 ≤ Z by grind) (show 0 ≤ D by grind))
  grind

theorem bandFlex (hc : CompleteUnit R) (hk : 1 ≤ K) (pa : 0 < a) (ha : 1 ≤ A^2*a)
    (az : a ≤ Z) (hA : 1 ≤ A^2) (hd : 1 ≤ D) (endp : K*b ≤ Z^2)
    (der : Ladder m (n+1)) (large : LargeRates m n b K a Z (A^2) D)
    (l : k ≤ n) (r : Roots (Stationary m) k b u)
    (above : ∀ i, i < k → a^2 ≤ K*u i) :
    (k:R)^2 ≤ 400000*(A^3)^2*Z*D := by
  have choose : ∀ i : Nat, ∃ z, i < k → a ≤ z ∧ z ≤ Z ∧ z^2 = K*u i := by
    intro i
    by_cases hi : i < k
    · obtain ⟨z,w⟩ := root_interval hc (show 0 < a by grind) az (above i hi)
        (le_trans (mul_le_mul_of_nonneg_left (r.range i hi).2 (by grind)) endp)
      exact ⟨z,fun _ => w⟩
    exact ⟨0,fun t => False.elim (hi t)⟩
  let z := fun i => Classical.choose (choose i)
  have v : ∀ i, i < k → a ≤ z i ∧ z i ≤ Z ∧ (z i)^2 = K*u i :=
    fun i => Classical.choose_spec (choose i)
  have band : Band z k a Z := fun i hi => ⟨(v i hi).1,(v i hi).2.1⟩
  have eq : Scaled u z k K := fun i hi => (v i hi).2.2
  obtain ⟨je,bl⟩ := large k l u z r eq band
  apply middleFlex pa ha az hA hd band je
  have w := Count.one hA hd
  rcases bl with v|⟨s,q,t⟩
  · obtain ⟨f,g,h⟩ := Count.low band w v
    exact ⟨f,by grind,h⟩
  cases k with
  | zero =>
    refine ⟨fun _ => 0,?_,by intro i hi; omega⟩
    rw [partialSum]; grind
  | succ k => exact shiftedPay hc q (fun i hi => der i (by omega)) r (by grind) eq pa w band t

theorem splitFlex (hc : CompleteUnit R) (hk : 1 ≤ K) (pa : 0 < a) (ha : 1 ≤ A^2*a)
    (az : a ≤ Z) (hA : 1 ≤ A^2) (hd : 1 ≤ D) (endp : K*b ≤ Z^2)
    (cutoff : a^2 ≤ K*h) (der : Ladder m (n+1))
    (lowData : SmallRates m g n h K c L) (large : LargeRates m n b K a Z (A^2) D)
    (r : Roots (Stationary m) n b x) :
    ∃ i j : Nat, n = i+j ∧ (i:R)^4 ≤ 663552*K ∧ (j:R)^2 ≤ 400000*(A^3)^2*Z*D := by
  obtain ⟨i,hi,p,q⟩ := splitAt r (show 0 < K by grind) a
  refine ⟨i,n-i,by omega,?_,?_⟩
  · have e : Roots (Stationary m) i h x := by
      refine ⟨?_,fun s t st ht => r.mono s t st (by omega),
        fun s t st ht => r.vanish s t st (by omega)⟩
      intro s hs
      refine ⟨(r.range s (by omega)).1,?_⟩
      apply (mul_le_mul_iff_of_pos_left (show 0 < K by grind)).mp
      have := p s hs
      grind
    have d : Ladder g (i+1) := fun j hj => lowData.deriv j (by omega)
    exact small hc hk lowData.len lowData.truncation d (fun j hj => der j (by omega))
      (fun j hj => lowData.sign j (by omega)) lowData.renewal lowData.hit
      lowData.path (lowData.survival i hi) e
  · exact bandFlex hc hk pa ha az hA hd endp der large (by omega)
      (tailRoots r i) (fun j hj => q (i+j) (by omega) (by omega))

#print axioms splitFlex

end Bridge

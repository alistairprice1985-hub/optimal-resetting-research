import OccDomain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys.Occ
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {bnd : R}
variable {F G U : Obs R}
variable {P : R → Obs R → R} {B : R}

theorem finite (l : Law w w₁ w₂ b c L₁ L₂ r P)
    (i : Domain w w₁ w₂ b c L₁ L₂ r F U (constant 1))
    (start : F.pre 0=0) (stop : F.post c=m) (lc : 0 ≤ c)
    (bp : 0 < B) (ub : Bound b c L₁ L₂ B F) (ht : 0 ≤ t) :
    ∃ v, Vol.Integral (survival P) t v ∧ t*survival P t ≤ v ∧ v ≤ B ∧
      m-2*B*survival P t ≤ v ∧ v ≤ m+2*B*survival P t := by
  have k := l.dynkin F U (constant 1) i t ht
  rw [start,stop] at k
  have low : Vol.Lower (survival P) t (0+(t-0)*survival P t) :=
    Vol.Lower.step .start ht (fun z a b => l.dec z t a b)
  have e := k.1 _ low
  have p := l.pos t ht
  have j := l.dec 0 t (le_refl _) ht
  rw [l.start] at j
  have u := l.bound F B t ht bp ub
  have v := ub.post c ⟨lc,le_refl _⟩
  rw [stop] at v
  have hv := mul_le_mul_of_nonneg_left v.2 (show 0 ≤ 1-survival P t by grind)
  have hv1 := mul_le_mul_of_nonneg_left v.2 p
  have hv2 := mul_le_mul_of_nonneg_left v.1 p
  refine ⟨_,k,?_,?_,?_,?_⟩ <;> grind

theorem approach (l : Law w w₁ w₂ b c L₁ L₂ r P)
    (i : Domain w w₁ w₂ b c L₁ L₂ r F U (constant 1))
    (start : F.pre 0=0) (stop : F.post c=m) (lc : 0 ≤ c)
    (bp : 0 < B) (ub : Bound b c L₁ L₂ B F) (ha : 0 ≤ a) (he : 0 < e) :
    ∃ t v, a ≤ t ∧ Vol.Integral (survival P) t v ∧ m-e < v ∧ v < m+e := by
  let t := a+(2*B*B+1)*e⁻¹
  have b2 := mul_pos bp bp
  have at' : a < t := by
    have := mul_pos (show 0 < 2*B*B+1 by grind) (inv_pos_iff.mpr he)
    unfold t
    grind
  have pt : 0 < t := lt_of_le_of_lt ha at'
  obtain ⟨v,k,q,z,u,w⟩ := finite l i start stop lc bp ub (le_of_lt pt)
  have h : 2*B*B < e*t := by
    have iv := Field.inv_mul_cancel (a:=e) (by grind)
    have k2 := congrArg (fun y => (2*B*B+1)*y) iv
    have k3 : e*(a+(2*B*B+1)*e⁻¹)=e*a+(2*B*B+1) := by grind
    have := mul_nonneg (le_of_lt he) ha
    unfold t
    grind
  have a1 := mul_le_mul_of_nonneg_left (le_trans q z) (show 0 ≤ 2*B by grind)
  have a2 : 2*B*survival P t < e := by
    by_cases s : e ≤ 2*B*survival P t
    · have := mul_le_mul_of_nonneg_left s (le_of_lt pt)
      grind
    grind
  exact ⟨t,v,le_of_lt at',k,by grind,by grind⟩

#print axioms finite
#print axioms approach
end Short.Phys.Occ

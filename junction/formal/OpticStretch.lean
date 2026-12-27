import OpticInstall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
variable {w f g : R → R} {K K' : R}
theorem expandReg (p : Reg L f) (i : 0<b) (e : b*X=L) :
    Reg X (fun t => f (b*t)) := by
  intro z j
  obtain ⟨A,r,s⟩ := p z j
  have m := fun {x y : R} (h : x≤y) => mul_le_mul_of_nonneg_left h (le_of_lt i)
  exact ⟨fun t => A (b*t),fun x y l d h => r _ _ (mul_nonneg (le_of_lt i) l) (m d)
    (by rw [←e];exact m h),fun x y l d h => s _ _ (mul_nonneg (le_of_lt i) l) (m d)
    (by rw [←e];exact m h)⟩
theorem expandPr (hc : CompleteUnit R) (p : Pr L f g) (i : 0<b) (e : b*X=L) :
    Pr X (fun t => f (b*t)) (fun t => b*g (b*t)) := by
  have bi : b⁻¹*b=1 := Field.inv_mul_cancel (by grind)
  have ib : b*b⁻¹=1 := Field.mul_inv_cancel (by grind)
  have sub (x y : R) (a : 0≤x) (d : x≤y) (h : y≤X) (t : R) (l : b*x≤t) (u : t≤b*y) :
      x≤b⁻¹*t ∧ b⁻¹*t≤y := by
    have j := mul_le_mul_of_nonneg_left l (le_of_lt (inv_pos_iff.mpr i))
    have k := mul_le_mul_of_nonneg_left u (le_of_lt (inv_pos_iff.mpr i))
    rw [←Semiring.mul_assoc,bi] at j k
    grind
  apply integrate hc ((expandReg p.ok i e).scale b)
  · intro x y t l d h w
    have m := (Pr.affine hc L 0 (b⁻¹*t)).compare p hc (mul_nonneg (le_of_lt i) l)
      (mul_le_mul_of_nonneg_left d (le_of_lt i)) (by rw [←e];exact mul_le_mul_of_nonneg_left h (le_of_lt i)) (by
        intro z a j
        obtain ⟨h1,h2⟩ := sub x y l d h z a j
        have v := w _ h1 h2
        rw [←Semiring.mul_assoc (a:=b) (b:=b⁻¹),ib,Semiring.one_mul] at v
        apply (mul_le_mul_iff_of_pos_left i).mp
        rw [←Semiring.mul_assoc,ib];grind)
    rw [show b⁻¹*t*(b*y)=b⁻¹*b*(t*y) by grind,show b⁻¹*t*(b*x)=b⁻¹*b*(t*x) by grind,bi] at m
    grind
  intro x y t l d h w
  have m := p.compare (Pr.affine hc L 0 (b⁻¹*t)) hc (mul_nonneg (le_of_lt i) l)
    (mul_le_mul_of_nonneg_left d (le_of_lt i)) (by rw [←e];exact mul_le_mul_of_nonneg_left h (le_of_lt i)) (by
      intro z a j
      obtain ⟨h1,h2⟩ := sub x y l d h z a j
      have v := w _ h1 h2
      rw [←Semiring.mul_assoc (a:=b) (b:=b⁻¹),ib,Semiring.one_mul] at v
      apply (mul_le_mul_iff_of_pos_left i).mp
      rw [←Semiring.mul_assoc,ib];grind)
  rw [show b⁻¹*t*(b*y)=b⁻¹*b*(t*y) by grind,show b⁻¹*t*(b*x)=b⁻¹*b*(t*x) by grind,bi] at m
  grind
#print axioms expandPr
end Optical
